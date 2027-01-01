/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWpSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWitEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Literal (`natVal` & `strVal`) Zero-Hyp — Shard 6a:
  Constructive Pure `SfBytesSoundDeclContainsCastB8` & 12-Pin Witnesses
  (`SingleFile/UnivV2PostIndLitWit`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Constructively proves `SfBytesSoundDeclContainsCastB8` (19-rule `CastB` `WFStd3CastB`,
`TrEnvCastB`, `EnvFreshAligned`, `VEnv.empty.LE`, consistency, AND full declaration containment!)
plus compile-time `MetaM`-verified `0`-hyp (`raw & whnf isForall = false`, every whnf conjunct
non-trivial) arch-free witness **`v2PiLit_archFree_sound_zero_hyp_witness`** certifying domain
membership in `lkSfV2SingleFileStd3NoMDataPostIndLitDom`, constructive
`SfBytesSoundDeclContainsCastB8`, AND 12-pin `lkenvKissatStrLit` certification
(`LkEnvContainsDecl` on every declaration of `v2LitKissatFullPreludeDecls` +
`lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20)`) on:
1. Complete 15-decl `bs_kissat_strlit_prelude` (`v2LitKissatFullPreludeLksfBytes`),
2. Complete 15-decl prelude + accepted `.quotDecl` (`v2LitKissatFullPreludeQuotLksfBytes`),
3. Complete 15-decl prelude + `kissat_unsat_ok` (`v2LitKissatFull16LksfBytes`),
4. `.lit (.natVal 42)` & `.lit (.strVal "ok")` post-inductive defs/thms (`v2LitNatStrLksfBytes`)!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLitWit leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWit

open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
  (v2Ind_recTypeExpr_instZero)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
  (v2Ind_extract_wfbSem_and_regimes)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase (lkMkRecName_eq_vNameMkRec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynSem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWitEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitTc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWpSpec

/-! ## 1. Pure Compositional Witness State & Step Lemmas -/

private def witOk (ds : List LkDecl) (hasNat hasEqRefl hasEq : Bool) (tab : V2PiLitSymTab)
    (used : List LkName) : Prop :=
  ∃ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv),
    WFStd3CastB (fun k => k ≤ 8) budSub bud env oc ∧
    TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧ Spec.VEnv.empty.LE env ∧
    lkenv.quotInit = false ∧
    v2MiqNatInv hasNat budSub env lkenv ∧
    v2MiqNoEqReflInv hasEqRefl lkenv ∧
    v2PiLitSymTabInv tab budSub env ∧
    (hasEq = true →
      lkQuotCheckEqTypePure lkenv = true ∧
      (∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]) ∧
      (∀ cv, lkenv.find? (lkStrName2 "Eq" "refl") = some cv → ∀ rv, cv ≠ .recInfo rv)) ∧
    (∀ nm, nm ∉ used → lkenv.find? nm = none) ∧
    (∀ d ∈ ds, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d)

private theorem witOk_empty : witOk [] false false false [] [] :=
  ⟨VBudget.empty, VBudget.empty, (fun _ _ _ _ _ _ => False), {}, Spec.VEnv.empty,
   WFStd3CastB.empty rfl (fun _ _ h => h), trEnvCastB_empty rfl (fun _ _ h => h),
   envFreshAligned_empty, Spec.VEnv.le_refl _, rfl,
   (fun h => by cases h), (fun _ => rfl), (fun _ h => nomatch h), (fun h => by cases h),
   (fun _ _ => rfl), (fun _ h => nomatch h)⟩

private theorem witOk_to_sound {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} (h : witOk ds hasNat hasEqRefl hasEq tab used) :
    SfStreamSoundDeclContainsCastB8 ds := by
  obtain ⟨budSub, bud, oc, lkenv, env, hwf, htr, hfr, hle, _, _, _, _, _, _, hcont⟩ := h
  exact ⟨budSub, bud, oc, lkenv, env, hwf, htr, hfr, hle,
    fun hF => wfStd3CastB_consistent_bounded hwf hF, hcont⟩

private theorem wit_name_ne {a b : LkName} (h : v2All5ZeroHypNameEq a b = false) : a ≠ b :=
  fun he => by
    subst he
    have go : ∀ n, v2All5ZeroHypNameEq n n = true := by
      intro n; induction n with
      | anonymous => rfl
      | str p s ih => simp [v2All5ZeroHypNameEq, ih]
      | num p k ih => simp [v2All5ZeroHypNameEq, ih]
    rw [go] at h; cases h

private theorem wit_not_mem {a : LkName} {xs : List LkName}
    (h : xs.all (fun x => !v2All5ZeroHypNameEq x a) = true) : a ∉ xs := fun hm => by
  have h1 := List.all_eq_true.mp h a hm
  simp only [Bool.not_eq_true'] at h1
  exact wit_name_ne h1 rfl

private theorem wit_list_find_append_none {xs ys : List (LkName × LkConstInfo)} {nm : LkName}
    (hx : xs.find? (fun p => p.1 == nm) = none) (hy : ys.find? (fun p => p.1 == nm) = none) :
    (xs ++ ys).find? (fun p => p.1 == nm) = none := by
  induction xs with
  | nil => exact hy
  | cons a as ih =>
    rw [List.cons_append, List.find?_cons]
    rw [List.find?_cons] at hx
    cases h : (a.1 == nm) with
    | true => rw [h] at hx; cases hx
    | false => rw [h] at hx; exact ih hx

private theorem wit_list_find_append_some_l {xs ys : List (LkName × LkConstInfo)} {nm : LkName}
    {v : LkName × LkConstInfo} (hx : xs.find? (fun p => p.1 == nm) = some v) :
    (xs ++ ys).find? (fun p => p.1 == nm) = some v := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    rw [List.cons_append, List.find?_cons]; rw [List.find?_cons] at hx
    cases h : (a.1 == nm) with
    | true => rw [h] at hx; exact hx
    | false => rw [h] at hx; exact ih hx

private theorem wit_list_find_append_some_r {xs ys : List (LkName × LkConstInfo)} {nm : LkName}
    {v : LkName × LkConstInfo} (hx : xs.find? (fun p => p.1 == nm) = none)
    (hy : ys.find? (fun p => p.1 == nm) = some v) :
    (xs ++ ys).find? (fun p => p.1 == nm) = some v := by
  induction xs with
  | nil => exact hy
  | cons a as ih =>
    rw [List.cons_append, List.find?_cons]; rw [List.find?_cons] at hx
    cases h : (a.1 == nm) with
    | true => rw [h] at hx; cases hx
    | false => rw [h] at hx; exact ih hx

private theorem wit_ctors_find_idx (lps : List LkName) (lkIt : LkInductiveType) (np : Nat)
    (hNd : (lkIt.ctors.map LkConstructor.name).Nodup) :
    let mkC := fun (i : Nat) (c : LkConstructor) =>
      (c.name, LkConstInfo.ctorInfo
        { toConstantVal := ⟨c.name, lps, c.type⟩, induct := lkIt.name, cidx := i
        , numParams := np, numFields := 0, isUnsafe := false })
    let pairs := lkIt.ctors.zipIdx.map fun p => mkC p.2 p.1
    (∀ (ci : Nat) (lkC : LkConstructor), lkIt.ctors[ci]? = some lkC →
      pairs.find? (fun p => p.1 == lkC.name) = some (mkC ci lkC)) ∧
    (∀ nm, (∀ c ∈ lkIt.ctors, c.name ≠ nm) → pairs.find? (fun p => p.1 == nm) = none) := by
  have go : ∀ (k : Nat) (cs : List LkConstructor), (cs.map LkConstructor.name).Nodup →
      let pairs := (cs.zipIdx k).map fun p =>
        (p.1.name, LkConstInfo.ctorInfo
          { toConstantVal := ⟨p.1.name, lps, p.1.type⟩, induct := lkIt.name, cidx := p.2
          , numParams := np, numFields := 0, isUnsafe := false })
      (∀ (ci : Nat) (lkC : LkConstructor), cs[ci]? = some lkC →
        pairs.find? (fun p => p.1 == lkC.name) = some (lkC.name, LkConstInfo.ctorInfo
          { toConstantVal := ⟨lkC.name, lps, lkC.type⟩, induct := lkIt.name, cidx := k + ci
          , numParams := np, numFields := 0, isUnsafe := false })) ∧
      (∀ nm, (∀ c ∈ cs, c.name ≠ nm) → pairs.find? (fun p => p.1 == nm) = none) := by
    intro k cs; induction cs generalizing k with
    | nil =>
      intro _; exact ⟨(fun _ _ h => by cases h), (fun _ _ => rfl)⟩
    | cons a as ih =>
      intro hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ih1, ih2⟩ := ih (k + 1) hnd.2
      refine ⟨fun ci lkC hget => ?_, fun nm hne => ?_⟩
      · cases ci with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          simp [List.zipIdx_cons, Nat.add_zero]
        | succ ci' =>
          simp only [List.getElem?_cons_succ] at hget
          have hmem : lkC ∈ as := List.mem_of_getElem? hget
          have hneA : a.name ≠ lkC.name := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
          simp only [List.zipIdx_cons, List.map_cons, List.find?_cons,
            beq_eq_false_iff_ne.mpr hneA]
          simpa [Nat.add_assoc, Nat.add_comm 1] using ih1 ci' lkC hget
      · have hneA : a.name ≠ nm := hne a List.mem_cons_self
        simp only [List.zipIdx_cons, List.map_cons, List.find?_cons,
          beq_eq_false_iff_ne.mpr hneA]
        exact ih2 nm fun c hc => hne c (List.mem_cons_of_mem _ hc)
  obtain ⟨h1, h2⟩ := go 0 lkIt.ctors hNd
  exact ⟨fun ci lkC hg => by simpa [Nat.zero_add] using h1 ci lkC hg, h2⟩

private theorem wit_nodup_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, wit_nodup_map hinj hnd.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj hfb ▸ hb)

private theorem wit_level_inst_wf {U U' : Nat} {ls : List VLevel}
    (hlen : ls.length = U) (hls : ∀ l ∈ ls, l.WF U') :
    ∀ (u : VLevel), u.WF U → (u.inst ls).WF U' := by
  intro u; induction u with
  | zero => intro _; trivial
  | succ u ih => exact ih
  | max u v ih1 ih2 => intro ⟨hu, hv⟩; exact ⟨ih1 hu, ih2 hv⟩
  | imax u v ih1 ih2 => intro ⟨hu, hv⟩; exact ⟨ih1 hu, ih2 hv⟩
  | param i =>
    intro hi; simp only [VLevel.inst]
    have hlt : i < ls.length := hlen.symm ▸ hi
    simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hls _ (List.getElem_mem hlt)

private theorem wit_expr_instL_levelWF {U U' : Nat} {ls : List VLevel}
    (hlen : ls.length = U) (hls : ∀ l ∈ ls, l.WF U') :
    ∀ (e : VExpr), e.LevelWF U → (e.instL ls).LevelWF U' := by
  intro e; induction e with
  | bvar _ => intro _; trivial
  | sort u => exact wit_level_inst_wf hlen hls u
  | const _ us =>
    intro hus l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
    exact wit_level_inst_wf hlen hls u (hus u hu)
  | app f a ih1 ih2 => intro ⟨hf, ha⟩; exact ⟨ih1 hf, ih2 ha⟩
  | lam A b ih1 ih2 => intro ⟨hA, hb⟩; exact ⟨ih1 hA, ih2 hb⟩
  | forallE A B ih1 ih2 => intro ⟨hA, hB⟩; exact ⟨ih1 hA, ih2 hB⟩

private theorem wit_expr_instL_closedN {ls : List VLevel} :
    ∀ (e : VExpr) (k : Nat), e.ClosedN k → (e.instL ls).ClosedN k := by
  intro e; induction e with
  | bvar _ => intro _ h; exact h
  | sort _ => intro _ _; trivial
  | const _ _ => intro _ _; trivial
  | app _ _ ih1 ih2 => intro k ⟨hf, ha⟩; exact ⟨ih1 k hf, ih2 k ha⟩
  | lam _ _ ih1 ih2 => intro k ⟨hA, hb⟩; exact ⟨ih1 k hA, ih2 (k + 1) hb⟩
  | forallE _ _ ih1 ih2 => intro k ⟨hA, hB⟩; exact ⟨ih1 k hA, ih2 (k + 1) hB⟩

private theorem wit_recWf_of_s13 {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor}
    (hCl : env.Closed) (hFr : EnvFreshAligned lkenv env) (hLpsNd : lps.Nodup)
    (hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) true false false false false) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
    (vd.recTypeExpr 0 vIt).WF lps.length 0 := by
  intro vIt vd
  obtain ⟨hOkNE, hResLvlWF, hIndAbsent, hRecAbsent, hIndNoQ, hTele1⟩ := hS1
  obtain ⟨hCtorNames, hCtorsNodup, hCtorsAbsent, hCtorsNoQ, hKFields, hRecFalse, hIdxNoOcc,
    hFUnivGuard, hCtorWFB, hEnvNR, hHEq, hHIff, hHNE, hHFal⟩ := hS3
  obtain ⟨_, hReg⟩ := v2Ind_extract_wfbSem_and_regimes lps lkIt params indices resLvl vCtors
    true false false false false false false (v2Obs_okInd1 lps) hCl hFr hOkNE hLpsNd hResLvlWF
    hIndAbsent hRecAbsent hCtorNames hCtorsNodup hCtorsAbsent hIndNoQ hCtorsNoQ
    (fun h => by cases h) (fun _ => rfl) (fun h => by cases h) (fun h => by cases h)
    (fun h => by cases h) (fun h => by cases h)
    ⟨hRecFalse, hIdxNoOcc, hFUnivGuard,
      fun us hlen hok => let ⟨hL, hP, hI⟩ := hTele1 us hlen hok; ⟨hL, hP, hI, hCtorWFB us hlen hok⟩,
      hEnvNR⟩
    ⟨hHEq, hHIff, hHNE, hHFal⟩
  rcases hReg with ⟨hwfb, _⟩ | ⟨hLE, _⟩ | ⟨_, _, isKC, _, hwfbC, _⟩
  · have hLk := addInduct_const_lookup hwfb.wf
    have hClA := VInductDecl.closed_addInduct hCl hwfb.wf
    have h0 := hClA.1 _ _ (hLk.2.2 0 (by simp))
    exact h0
  · cases hLE
  · let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    have hLk := addInduct_const_lookup hwfbC.wf
    have hClA := VInductDecl.closed_addInduct hCl hwfbC.wf
    have hWfC : (vdC.recTypeExpr 0 vIt).WF (lps.length + 1) 0 := by
      have h0 := hClA.1 _ _ (hLk.2.2 0 (by simp))
      exact h0
    have hRecInst := v2Ind_recTypeExpr_instZero (vd := vdC) (d := 0) (vIt := vIt) rfl hwfbC.wf
      (by simp [vdC, vd, v2Obs_singleVd])
    have hRecSmall : ({ vdC with largeElim := false, isK := false }).recTypeExpr 0 vIt =
        vd.recTypeExpr 0 vIt := rfl
    rw [← hRecSmall, ← hRecInst]
    have hWfLs : ∀ l ∈ (.zero :: VLevel.params lps.length), l.WF lps.length := fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl'
      · trivial
      · exact VLevel.params_wf lps.length l hl'
    exact ⟨wit_expr_instL_levelWF (by simp [VLevel.params_length]) hWfLs _ hWfC.1,
      wit_expr_instL_closedN _ 0 hWfC.2⟩

private theorem wit_step_ind_at {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hfr : EnvFreshAligned lkenv env) (hle0 : Spec.VEnv.empty.LE env)
    (hqi0 : lkenv.quotInit = false)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRf0 : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hTab0 : v2PiLitSymTabInv tab budSub env)
    (hEq0 : hasEq = true →
      lkQuotCheckEqTypePure lkenv = true ∧
      (∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]) ∧
      (∀ cv, lkenv.find? (lkStrName2 "Eq" "refl") = some cv → ∀ rv, cv ≠ .recInfo rv))
    (hUnused0 : ∀ nm, nm ∉ used → lkenv.find? nm = none)
    (hCont0 : ∀ d ∈ ds, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d)
    (hLpsNd : lps.Nodup) (hCtNd : (lkIt.ctors.map LkConstructor.name).Nodup)
    (hIndNeRec : lkIt.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hFreshInd : lkIt.name ∉ used)
    (hFreshRec : vNameToLkName (lkNameToVName lkIt.name).mkRec ∉ used)
    (hFreshCt : ∀ c ∈ lkIt.ctors, c.name ∉ used ∧ c.name ≠ lkIt.name ∧
      c.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hNoRfDecl : v2MiqDeclDeclaresEqRefl (.inductDecl lps params.length [lkIt] false) = false ∨
      hasEqRefl || v2MiqDeclDeclaresEqRefl (.inductDecl lps params.length [lkIt] false) = true)
    (hNatTy : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = true →
      indices = [] ∧ resLvl = .succ .zero)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl false false).indTypeExpr ⟨lkNameToVName lkIt.name, indices, vCtors⟩))
    (hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hCtorTr : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vCtors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      TrExprS ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl false false).addIndTypes env) lkenv lps .empty lkC.type
        ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          resLvl false false).ctorTypeExpr ⟨lkNameToVName lkIt.name, indices, vCtors⟩ vC))
    (hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) true false false false false)
    (hEqOut : ∀ (lkenv' : LkEnv),
      (lkenv'.find? lkIt.name = some (.inductInfo
        { toConstantVal := ⟨lkIt.name, lps, lkIt.type⟩, numParams := params.length
        , numIndices := indices.length, all := [lkIt.name]
        , ctors := lkIt.ctors.map LkConstructor.name, numNested := 0, isRec := true
        , isUnsafe := false, isReflexive := false })) →
      (∀ ci lkC, lkIt.ctors[ci]? = some lkC →
        lkenv'.find? lkC.name = some (.ctorInfo
          { toConstantVal := ⟨lkC.name, lps, lkC.type⟩, induct := lkIt.name, cidx := ci
          , numParams := params.length, numFields := 0, isUnsafe := false })) →
      (hasEq || v2MiqIsCanonEqDecl (.inductDecl lps params.length [lkIt] false)) = true →
      hasEq = false →
      lkQuotCheckEqTypePure lkenv' = true ∧
      (∀ iv, lkenv'.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]) ∧
      (∀ cv, lkenv'.find? (lkStrName2 "Eq" "refl") = some cv → ∀ rv, cv ≠ .recInfo rv)) :
    let d := LkDecl.inductDecl lps params.length [lkIt] false
    let newNames := vNameToLkName (lkNameToVName lkIt.name).mkRec ::
      lkIt.name :: lkIt.ctors.map LkConstructor.name
    witOk (ds ++ [d]) (hasNat || v2MiqIsCanonNatDecl d)
      (hasEqRefl || v2MiqDeclDeclaresEqRefl d)
      (hasEq || v2MiqIsCanonEqDecl d) (v2PiLitIndEntries d ++ tab) (newNames ++ used) := by
  intro d newNames
  have hIndAbs : lkenv.find? lkIt.name = none := hUnused0 _ hFreshInd
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none :=
    hUnused0 _ hFreshRec
  have hCtAbs : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none := fun c hc =>
    hUnused0 _ (hFreshCt c hc).1
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
  let recNm : LkName := vNameToLkName vIt.name.mkRec
  have hRecWf := wit_recWf_of_s13 htr.wf_cast.closed hfr hLpsNd hS1 hS3
  let iv : LkInductiveVal :=
    { toConstantVal := ⟨lkIt.name, lps, lkIt.type⟩, numParams := params.length
    , numIndices := indices.length, all := [lkIt.name]
    , ctors := lkIt.ctors.map LkConstructor.name, numNested := 0, isRec := true
    , isUnsafe := false, isReflexive := false }
  let rv : LkRecursorVal :=
    { toConstantVal := ⟨recNm, lps, v2All5ZeroHyp_vExprToLkExpr lps (vd.recTypeExpr 0 vIt)⟩
    , all := [lkIt.name], numParams := params.length, numMotives := 1
    , numMinors := lkIt.ctors.length, numIndices := indices.length, rules := [], k := false
    , isUnsafe := false }
  let mkC := fun (i : Nat) (c : LkConstructor) =>
    (c.name, LkConstInfo.ctorInfo
      { toConstantVal := ⟨c.name, lps, c.type⟩, induct := lkIt.name, cidx := i
      , numParams := params.length, numFields := 0, isUnsafe := false })
  let cPairs := lkIt.ctors.zipIdx.map fun p => mkC p.2 p.1
  let lkenv' : LkEnv :=
    { lkenv with constants := (recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
        lkenv.constants) }
  obtain ⟨hCFind, hCNone⟩ := wit_ctors_find_idx lps lkIt params.length hCtNd
  have hFindOld : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hfd
    have hNeR : recNm ≠ nm := fun h => by rw [← h, hRecAbs] at hfd; cases hfd
    have hNeI : lkIt.name ≠ nm := fun h => by rw [← h, hIndAbs] at hfd; cases hfd
    have hNeC : ∀ c ∈ lkIt.ctors, c.name ≠ nm := fun c hc h => by
      rw [← h, hCtAbs c hc] at hfd; cases hfd
    dsimp only [lkenv', LkEnv.find?] at hfd ⊢
    cases hf0 : lkenv.constants.find? (fun p => p.1 == nm) with
    | none => rw [hf0] at hfd; cases hfd
    | some p =>
      rw [hf0] at hfd
      have h1 : ((recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
          lkenv.constants)).find? (fun p => p.1 == nm) = some p := by
        rw [List.find?_cons, beq_eq_false_iff_ne.mpr hNeR]
        exact wit_list_find_append_some_r (hCNone nm hNeC)
          (by rw [List.find?_cons, beq_eq_false_iff_ne.mpr hNeI]; exact hf0)
      rw [h1]; exact hfd
  have hFindInd : lkenv'.find? lkIt.name = some (.inductInfo iv) := by
    dsimp only [lkenv', LkEnv.find?]
    have h1 : ((recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
        lkenv.constants)).find? (fun p => p.1 == lkIt.name) = some (lkIt.name, .inductInfo iv) := by
      rw [List.find?_cons, beq_eq_false_iff_ne.mpr hIndNeRec.symm]
      exact wit_list_find_append_some_r (hCNone lkIt.name fun c hc => (hFreshCt c hc).2.1)
        (by simp)
    rw [h1]; rfl
  have hFindRec : lkenv'.find? recNm = some (.recInfo rv) := by
    dsimp only [lkenv', LkEnv.find?]; simp
  have hFindCtor : ∀ ci lkC, lkIt.ctors[ci]? = some lkC →
      lkenv'.find? lkC.name = some (mkC ci lkC).2 := by
    intro ci lkC hg
    have hmem := List.mem_of_getElem? hg
    dsimp only [lkenv', LkEnv.find?]
    have h1 : ((recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
        lkenv.constants)).find? (fun p => p.1 == lkC.name) = some (mkC ci lkC) := by
      rw [List.find?_cons, beq_eq_false_iff_ne.mpr (hFreshCt lkC hmem).2.2.symm]
      exact wit_list_find_append_some_l (hCFind ci lkC hg)
    rw [h1]; rfl
  have hFindNewOrOld : ∀ nm ci, lkenv'.find? nm = some ci →
      (nm = recNm ∧ ci = .recInfo rv) ∨
      (∃ ci0 lkC, lkIt.ctors[ci0]? = some lkC ∧ nm = lkC.name ∧ ci = (mkC ci0 lkC).2) ∨
      (nm = lkIt.name ∧ ci = .inductInfo iv) ∨
      lkenv.find? nm = some ci := by
    intro nm ci hfd
    by_cases hR : nm = recNm
    · subst hR; rw [hFindRec] at hfd; cases hfd; exact Or.inl ⟨rfl, rfl⟩
    by_cases hC : ∃ c ∈ lkIt.ctors, c.name = nm
    · obtain ⟨lkC, hmem, rfl⟩ := hC
      obtain ⟨ci0, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hg := List.getElem?_eq_getElem hlt
      rw [hFindCtor ci0 _ hg] at hfd; cases hfd
      exact Or.inr (Or.inl ⟨ci0, _, hg, rfl, rfl⟩)
    by_cases hI : nm = lkIt.name
    · subst hI; rw [hFindInd] at hfd; cases hfd; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hNeC : ∀ c ∈ lkIt.ctors, c.name ≠ nm := fun c hc he => hC ⟨c, hc, he⟩
    dsimp only [lkenv', LkEnv.find?] at hfd
    cases hf : lkenv.constants.find? (fun p => p.1 == nm) with
    | some p =>
      have h1 : ((recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
          lkenv.constants)).find? (fun p => p.1 == nm) = some p := by
        rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hR)]
        exact wit_list_find_append_some_r (hCNone nm hNeC)
          (by rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hI)]; exact hf)
      rw [h1] at hfd
      exact Or.inr (Or.inr (Or.inr (by dsimp only [LkEnv.find?]; rw [hf]; exact hfd)))
    | none =>
      have h1 : ((recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
          lkenv.constants)).find? (fun p => p.1 == nm) = none := by
        rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hR)]
        exact wit_list_find_append_none (hCNone nm hNeC)
          (by rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hI)]; exact hf)
      rw [h1] at hfd; cases hfd
  have hDomCl : AddInductDomainClosed lkenv lkenv' [lkIt] := by
    intro nm ci hfd
    rcases hFindNewOrOld nm ci hfd with ⟨rfl, rfl⟩ | ⟨ci0, lkC, hg, rfl, rfl⟩ | ⟨rfl, rfl⟩ | hOld
    · exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨rfl, rv, rfl⟩)⟩
    · exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inl ⟨ci0, lkC, hg, rfl, _, rfl⟩)⟩
    · exact Or.inr ⟨0, lkIt, rfl, Or.inl ⟨rfl, iv, rfl⟩⟩
    · exact Or.inl hOld
  have hAddIndLe : env.LE (vd.addIndTypes env) := by
    refine ⟨fun nm vc h => ?_, fun r hr => hr⟩
    dsimp only [VInductDecl.addIndTypes, vd, v2Obs_singleVd, List.foldl, Spec.VEnv.addConstRaw]
    have hne : nm ≠ vIt.name := fun he => by
      subst he
      have hNone : env.constants vIt.name = none := by
        simpa [vIt, vNameToLkName_lkNameToVName] using hfr lkIt.name hIndAbs
      rw [hNone] at h; cases h
    rw [ite_eq_right hne]; exact h
  have hS6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false false :=
    ⟨rfl, hFindOld, hDomCl,
     ⟨iv, hFindInd, hLpsNd, rfl, trExprS_mono_env hAddIndLe hFindOld hIndTr⟩,
     fun ci lkC vC hg1 hg2 =>
       let ⟨hNm, hTrC⟩ := hCtorTr ci lkC vC hg1 hg2
       ⟨hNm, _, hFindCtor ci lkC hg1, hLpsNd, rfl,
         trExprS_mono_env (Spec.VEnv.le_refl _) hFindOld hTrC⟩,
     ⟨rv, hFindRec, fun _ => ⟨rfl, rfl⟩, hLpsNd, rfl,
       v2Miq_vExprToLkExpr_tr hLpsNd hRecWf (fun _ hi => nomatch hi)⟩⟩
  have hS2 : v2Stage2CheckOk lkIt indices resLvl true false false false false false false :=
    ⟨(fun h => by cases h), (fun _ => rfl), (fun h => by cases h), (fun h => by cases h),
     (fun h => by cases h), (fun h => by cases h)⟩
  obtain ⟨budSub', bud', oc', lkenvC', env', hwf', htr', hRel', hFrC', hle', hLkI, hVI, hNat',
    hTab'⟩ :=
    v2PiLit_indStep_canonicalize htr (v2MiqLkEnvRel_refl lkenv) hfr hNat0 hTab0 hLpsNd hS1 hS2 hS3
      hS6
      (trExprS_mono_env hAddIndLe (fun _ _ h => h) hIndTr)
      (fun i hi1 hi2 => (hCtorTr i _ _ (List.getElem?_eq_getElem hi1)
        (List.getElem?_eq_getElem hi2)).2)
      hNatTy
  have hUnused' : ∀ nm, nm ∉ newNames ++ used → lkenvC'.find? nm = none := by
    intro nm hnm
    rw [← hRel'.2.1 nm]
    cases hf : lkenv'.find? nm with
    | none => rfl
    | some ci =>
      exfalso; apply hnm
      rcases hFindNewOrOld nm ci hf with ⟨rfl, _⟩ | ⟨_, lkC, hg, rfl, _⟩ | ⟨rfl, _⟩ | hOld
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (List.mem_of_getElem? hg))))
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ (Classical.byContradiction fun hnu => by
          rw [hUnused0 nm hnu] at hOld; cases hOld)
  have hNoRf' : v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenvC' := by
    intro hF
    rcases hNoRfDecl with hDeclF | hT
    · simp only [Bool.or_eq_false_iff] at hF
      rw [← hRel'.2.1]
      cases hf : lkenv'.find? (lkStrName2 "Eq" "refl") with
      | none => rfl
      | some ci =>
        exfalso
        simp only [v2MiqDeclDeclaresEqRefl, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_false_iff, List.any_eq_false] at hDeclF
        rcases hFindNewOrOld _ ci hf with ⟨h1, _⟩ | ⟨_, lkC, hg, h1, _⟩ | ⟨h1, _⟩ | hOld
        · have hRecEq : recNm = LkName.str lkIt.name "rec".toUTF8.toList := by
            dsimp only [recNm, vIt]; rw [← lkMkRecName_eq_vNameMkRec]
          rw [← hRecEq, ← h1] at hDeclF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") =
              true := by t_kernel_rfl
          rw [ht] at hDeclF; cases hDeclF.1.2
        · have hC := hDeclF.2 lkC (List.mem_of_getElem? hg)
          rw [← h1] at hC
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") =
              true := by t_kernel_rfl
          exact hC ht
        · rw [← h1] at hDeclF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") =
              true := by t_kernel_rfl
          rw [ht] at hDeclF; cases hDeclF.1.1
        · have hAbs := hNoRf0 hF.1; rw [hAbs] at hOld; cases hOld
    · have hT' : (hasEqRefl || v2MiqDeclDeclaresEqRefl d) = true := hT
      rw [hT'] at hF; cases hF
  have hNatC' : v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenvC' := by
    intro hT
    obtain ⟨hC, hB, ivN, hIvN⟩ := hNat' hT
    have hIvC := (hRel'.2.2.1 _ _ hIvN).resolve_left fun ⟨_, h⟩ => by cases h
    exact ⟨hC, hB, ivN, hIvC⟩
  have hEqC' : (hasEq || v2MiqIsCanonEqDecl d) = true →
      lkQuotCheckEqTypePure lkenvC' = true ∧
      (∀ iv0, lkenvC'.find? (lkStrName1 "Eq") = some (.inductInfo iv0) →
        iv0.ctors = [lkStrName2 "Eq" "refl"]) ∧
      (∀ cv0, lkenvC'.find? (lkStrName2 "Eq" "refl") = some cv0 → ∀ rv0, cv0 ≠ .recInfo rv0) := by
    intro hOr
    cases hE0 : hasEq with
    | true =>
      obtain ⟨hQ0, hIv0, hCv0⟩ := hEq0 hE0
      have hPresC : ∀ nm ci, lkenv.find? nm = some ci → (∀ rv0, ci ≠ .recInfo rv0) →
          lkenvC'.find? nm = some ci := fun nm ci hfd hnr =>
        (hRel'.2.2.1 nm ci (hFindOld nm ci hfd)).resolve_left fun ⟨rv0, h⟩ => hnr rv0 h
      have hEqEx : ∃ ivE, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo ivE) := by
        unfold lkQuotCheckEqTypePure at hQ0
        cases h : lkenv.find? (lkStrName1 "Eq") with
        | none => rw [h] at hQ0; cases hQ0
        | some ci => cases ci with
          | inductInfo ivE => exact ⟨ivE, rfl⟩
          | _ => rw [h] at hQ0; cases hQ0
      obtain ⟨ivE, hIvE⟩ := hEqEx
      have hIvEC := hPresC _ _ hIvE (fun _ h => by cases h)
      have hRfName := hIv0 ivE hIvE
      have hRfEx : ∃ rci, lkenv.find? (lkStrName2 "Eq" "refl") = some rci := by
        unfold lkQuotCheckEqTypePure at hQ0; rw [hIvE] at hQ0; dsimp only at hQ0
        rw [hRfName] at hQ0
        rcases ivE with ⟨⟨_, lpsE, tyE⟩, _, _, _, _, _, _, _, _⟩
        cases lpsE with
        | nil => cases hQ0
        | cons u rest => cases rest with
          | cons _ _ => cases hQ0
          | nil =>
            dsimp only at hQ0
            by_cases heqv : (lkExpectedEqType u).eqv tyE = true
            · rw [ite_eq_left heqv] at hQ0
              cases hr : lkenv.find? (lkStrName2 "Eq" "refl") with
              | none => rw [hr] at hQ0; cases hQ0
              | some rci => exact ⟨rci, rfl⟩
            · rw [ite_eq_right heqv] at hQ0; cases hQ0
      obtain ⟨rci, hRci⟩ := hRfEx
      have hRciC := hPresC _ _ hRci (hCv0 rci hRci)
      refine ⟨?_, fun iv1 h1 => by rw [hIvEC] at h1; cases h1; exact hRfName,
        fun cv1 h1 rv1 => by rw [hRciC] at h1; cases h1; exact hCv0 rci hRci rv1⟩
      unfold lkQuotCheckEqTypePure at hQ0 ⊢
      rw [hIvE] at hQ0; dsimp only at hQ0; rw [hRfName] at hQ0
      rw [hIvEC]; dsimp only; rw [hRfName]
      rcases ivE with ⟨⟨_, lpsE, tyE⟩, _, _, _, _, _, _, _, _⟩
      cases lpsE with
      | nil => cases hQ0
      | cons u rest => cases rest with
        | cons _ _ => cases hQ0
        | nil =>
          dsimp only at hQ0 ⊢
          by_cases heqv : (lkExpectedEqType u).eqv tyE = true
          · rw [ite_eq_left heqv] at hQ0 ⊢; rw [hRci] at hQ0; rw [hRciC]; exact hQ0
          · rw [ite_eq_right heqv] at hQ0; cases hQ0
    | false =>
      have hFindC_ind : lkenvC'.find? lkIt.name = some (.inductInfo iv) :=
        (hRel'.2.2.1 _ _ hFindInd).resolve_left fun ⟨_, h⟩ => by cases h
      have hFindC_ct : ∀ ci lkC, lkIt.ctors[ci]? = some lkC →
          lkenvC'.find? lkC.name = some (mkC ci lkC).2 := fun ci lkC hg =>
        (hRel'.2.2.1 _ _ (hFindCtor ci lkC hg)).resolve_left fun ⟨_, h⟩ => by cases h
      exact hEqOut lkenvC' hFindC_ind hFindC_ct hOr hE0
  refine ⟨budSub', bud', oc', lkenvC', env', hwf', htr', hFrC',
    Spec.VEnv.le_trans hle0 hle', hRel'.1.symm.trans hqi0, hNatC', hNoRf', hTab', hEqC',
    hUnused', ?_⟩
  intro d0 hd0
  rw [List.mem_append, List.mem_singleton] at hd0
  rcases hd0 with hOld | rfl
  · obtain ⟨hCLo, hCVo⟩ := hCont0 d0 hOld
    exact ⟨lkEnvContainsDecl_mono_of_vEnv_le htr hle' hFrC' hCLo,
      vEnvContainsDecl_mono_le hle' hCVo⟩
  · exact ⟨hLkI, hVI⟩

private theorem witOk_finish_quot {ds : List LkDecl} {hasNat hasEqRefl : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} (hW : witOk ds hasNat hasEqRefl true tab used)
    (hNoQ : lkStrName1 "Quot" ∉ used) (hNoQMk : lkStrName2 "Quot" "mk" ∉ used)
    (hNoQLift : lkStrName2 "Quot" "lift" ∉ used) (hNoQInd : lkStrName2 "Quot" "ind" ∉ used) :
    SfStreamSoundDeclContainsCastB8 (ds ++ [.quotDecl]) := by
  obtain ⟨budSub, bud, oc, lkenv, env, hwf, htr, hfr, hle0, hqi0, hNat0, _, hTab0, hEq0, hUnused0,
    hCont0⟩ := hW
  obtain ⟨hQChk, hReflName, hReflCtor⟩ := hEq0 rfl
  have hNc : ∀ nm, nm ∉ used → lkenv.contains nm = false := fun nm hnu => by
    simp [LkEnv.contains, hUnused0 nm hnu]
  have hPure : ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv' := by
    refine ⟨LkEnv.mk
      ((lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
       (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
       (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
       (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants)
      true lkenv.trustLevel, ?_⟩
    unfold lkEnvAddQuotPure
    simp only [hqi0, Bool.false_eq_true, ↓reduceIte, hQChk, Bool.not_true,
      hNc _ hNoQ, hNc _ hNoQMk, hNc _ hNoQLift, hNc _ hNoQInd, Bool.or_self]
  obtain ⟨lkenv', hqOk⟩ := hPure
  obtain ⟨bS', b', oc', lkeC', e', hwf', htr', _, hFrC', hle', hCL', hCV', _, _⟩ :=
    v2PiLit_quotStep_canonicalize htr (v2MiqLkEnvRel_refl lkenv) hfr hNat0 hTab0 hReflName
      hReflCtor hqOk
  refine ⟨bS', b', oc', lkeC', e', hwf', htr', hFrC', Spec.VEnv.le_trans hle0 hle',
    fun hF => wfStd3CastB_consistent_bounded hwf' hF, fun d0 hd0 => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hd0
  rcases hd0 with hOld | rfl
  · obtain ⟨hCLo, hCVo⟩ := hCont0 d0 hOld
    exact ⟨lkEnvContainsDecl_mono_of_vEnv_le htr hle' hFrC' hCLo,
      vEnvContainsDecl_mono_le hle' hCVo⟩
  · exact ⟨hCL', hCV'⟩

/-! ## 2. Generic `wit_step_base` & `wit_step_extra` Dispatchers -/

private theorem wit_step_base {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType} (hW : witOk ds hasNat hasEqRefl hasEq tab used)
    (hInd : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true)
    (hLpsNd : lps.Nodup) (hCtNd : (lkIt.ctors.map LkConstructor.name).Nodup)
    (hIndNeRec : lkIt.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hFreshInd : lkIt.name ∉ used)
    (hFreshRec : vNameToLkName (lkNameToVName lkIt.name).mkRec ∉ used)
    (hFreshCt : ∀ c ∈ lkIt.ctors, c.name ∉ used ∧ c.name ≠ lkIt.name ∧
      c.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hNoEq : v2MiqIsCanonEqDecl (.inductDecl lps np [lkIt] false) = false)
    (hNoNat : v2MiqIsCanonNatDecl (.inductDecl lps np [lkIt] false) = false)
    (hNoRf : v2MiqDeclDeclaresEqRefl (.inductDecl lps np [lkIt] false) = false) :
    let d := LkDecl.inductDecl lps np [lkIt] false
    let newNames := vNameToLkName (lkNameToVName lkIt.name).mkRec ::
      lkIt.name :: lkIt.ctors.map LkConstructor.name
    witOk (ds ++ [d]) hasNat hasEqRefl hasEq (v2PiLitIndEntries d ++ tab) (newNames ++ used) := by
  obtain ⟨budSub, bud, oc, lkenv, env, _, htr, hfr, hle0, hqi0, hNat0, hNoRf0, hTab0, hEq0,
    hUnused0, hCont0⟩ := hW
  have hIndAbs : lkenv.find? lkIt.name = none := hUnused0 _ hFreshInd
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none :=
    hUnused0 _ hFreshRec
  have hCtAbs : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none := fun c hc =>
    hUnused0 _ (hFreshCt c hc).1
  obtain ⟨params, indices, resLvl, vCtors, hParLen, _, _, hIndTr, hS1, _, _, hCtorTr, hS3Of⟩ :=
    v2All5ZeroHyp_indDecl_specs (budSub := budSub) (env := env) (lkenv := lkenv)
      hInd hLpsNd hIndAbs hRecAbs hfr htr.wf_cast.closed
  subst hParLen
  have hCtVNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup := by
    have hinj : Function.Injective lkNameToVName := fun a b h => by
      have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1
    have hmp : lkIt.ctors.map (fun c => lkNameToVName c.name) =
        (lkIt.ctors.map LkConstructor.name).map lkNameToVName := by
      rw [List.map_map]; rfl
    rw [hmp]; exact wit_nodup_map hinj hCtNd
  have hCtAbsV : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec := fun c hc =>
    ⟨hCtAbs c hc, fun h => (hFreshCt c hc).2.1 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1),
      fun h => (hFreshCt c hc).2.2 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1)⟩
  have hS3 := hS3Of true false false hCtVNd hCtAbsV (fun h => by cases h)
  have hStep := wit_step_ind_at htr hfr hle0 hqi0 hNat0 hNoRf0 hTab0 hEq0 hUnused0 hCont0 hLpsNd
    hCtNd
    hIndNeRec hFreshInd hFreshRec hFreshCt (Or.inl hNoRf) (fun h => by rw [hNoNat] at h; cases h)
    hIndTr hS1 hCtorTr hS3 (fun _ _ _ hOr hF => by rw [hF, hNoEq] at hOr; cases hOr)
  simpa [hNoNat, hNoRf, hNoEq] using hStep

private theorem wit_step_extra {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType} (hW : witOk ds hasNat hasEqRefl hasEq tab used)
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true)
    (hLpsNd : lps.Nodup) (hCtNd : (lkIt.ctors.map LkConstructor.name).Nodup)
    (hIndNeRec : lkIt.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hFreshInd : lkIt.name ∉ used)
    (hFreshRec : vNameToLkName (lkNameToVName lkIt.name).mkRec ∉ used)
    (hFreshCt : ∀ c ∈ lkIt.ctors, c.name ∉ used ∧ c.name ≠ lkIt.name ∧
      c.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hNoRfDecl : v2MiqDeclDeclaresEqRefl (.inductDecl lps np [lkIt] false) = false ∨
      hasEqRefl || v2MiqDeclDeclaresEqRefl (.inductDecl lps np [lkIt] false) = true)
    (hEqOut : ∀ (lkenv' : LkEnv) (ni : Nat),
      (lkenv'.find? lkIt.name = some (.inductInfo
        { toConstantVal := ⟨lkIt.name, lps, lkIt.type⟩, numParams := np
        , numIndices := ni, all := [lkIt.name]
        , ctors := lkIt.ctors.map LkConstructor.name, numNested := 0, isRec := true
        , isUnsafe := false, isReflexive := false })) →
      (∀ ci lkC, lkIt.ctors[ci]? = some lkC →
        lkenv'.find? lkC.name = some (.ctorInfo
          { toConstantVal := ⟨lkC.name, lps, lkC.type⟩, induct := lkIt.name, cidx := ci
          , numParams := np, numFields := 0, isUnsafe := false })) →
      (hasEq || v2MiqIsCanonEqDecl (.inductDecl lps np [lkIt] false)) = true →
      hasEq = false →
      lkQuotCheckEqTypePure lkenv' = true ∧
      (∀ iv, lkenv'.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]) ∧
      (∀ cv, lkenv'.find? (lkStrName2 "Eq" "refl") = some cv → ∀ rv, cv ≠ .recInfo rv)) :
    let d := LkDecl.inductDecl lps np [lkIt] false
    let newNames := vNameToLkName (lkNameToVName lkIt.name).mkRec ::
      lkIt.name :: lkIt.ctors.map LkConstructor.name
    witOk (ds ++ [d]) (hasNat || v2MiqIsCanonNatDecl d)
      (hasEqRefl || v2MiqDeclDeclaresEqRefl d)
      (hasEq || v2MiqIsCanonEqDecl d) (v2PiLitIndEntries d ++ tab) (newNames ++ used) := by
  obtain ⟨budSub, bud, oc, lkenv, env, _, htr, hfr, hle0, hqi0, hNat0, hNoRf0, hTab0, hEq0,
    hUnused0, hCont0⟩ := hW
  have hIndAbs : lkenv.find? lkIt.name = none := hUnused0 _ hFreshInd
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none :=
    hUnused0 _ hFreshRec
  have hCtAbs : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none := fun c hc =>
    hUnused0 _ (hFreshCt c hc).1
  obtain ⟨params, indices, resLvl, vCtors, hParLen, hNatTy, _, _, hIndTr, hS1, _, _, hCtorTr,
    hS3Of⟩ := v2Miq_extraIndDecl_specs (budSub := budSub) (env := env) (lkenv := lkenv)
      hInd hIndAbs hRecAbs hfr htr.wf_cast.closed hNat0 hNoRf0
  subst hParLen
  have hCtVNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup := by
    have hinj : Function.Injective lkNameToVName := fun a b h => by
      have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1
    have hmp : lkIt.ctors.map (fun c => lkNameToVName c.name) =
        (lkIt.ctors.map LkConstructor.name).map lkNameToVName := by
      rw [List.map_map]; rfl
    rw [hmp]; exact wit_nodup_map hinj hCtNd
  have hCtAbsV : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec := fun c hc =>
    ⟨hCtAbs c hc, fun h => (hFreshCt c hc).2.1 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1),
      fun h => (hFreshCt c hc).2.2 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1)⟩
  have hS3 := hS3Of true false false hCtVNd hCtAbsV (fun h => by cases h)
  exact wit_step_ind_at htr hfr hle0 hqi0 hNat0 hNoRf0 hTab0 hEq0 hUnused0 hCont0 hLpsNd hCtNd
    hIndNeRec hFreshInd hFreshRec hFreshCt hNoRfDecl hNatTy hIndTr hS1 hCtorTr hS3
    (fun lkenv' h1 h2 h3 h4 => hEqOut lkenv' indices.length h1 h2 h3 h4)

private theorem wit_eq_ty_eqv :
    (lkExpectedEqType (lkStrName1 "u")).eqv v2MiqEqIt.type = true := by
  simp [lkExpectedEqType, lkQuotRelTy, v2MiqEqIt, LkExpr.eqv, LkExpr.eqWith]

private theorem wit_eq_refl_ty_eqv :
    (LkExpr.forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
      (.forallE (lkStrName1 "a") (.bvar 0)
        (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")]) (.bvar 1))
          (.bvar 0)) (.bvar 0)) .default) .default).eqv
      (lkExpectedEqReflType (lkStrName1 "u")) = true := by
  simp [lkExpectedEqReflType, LkExpr.eqv, LkExpr.eqWith]

private theorem wit_eq_rec_eq :
    vNameToLkName (lkNameToVName v2MiqEqIt.name).mkRec = lkStrName2 "Eq" "rec" := by t_kernel_rfl

private theorem wit_eq_is_nat_false :
    v2MiqIsCanonNatDecl (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) = false := by
  t_kernel_rfl

private theorem wit_eq_decl_refl_true :
    v2MiqDeclDeclaresEqRefl (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) = true := by
  t_kernel_rfl

private theorem wit_eq_is_eq_true :
    v2MiqIsCanonEqDecl (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) = true := by
  t_kernel_rfl

private theorem wit_step_eq {ds : List LkDecl} {hasNat : Bool} {tab : V2PiLitSymTab}
    {used : List LkName} (hW : witOk ds hasNat false false tab used)
    (hF1 : lkStrName1 "Eq" ∉ used)
    (hF2 : lkStrName2 "Eq" "rec" ∉ used)
    (hF3 : lkStrName2 "Eq" "refl" ∉ used) :
    witOk (ds ++ [v2MiqEqDecl]) hasNat true true (v2PiLitIndEntries v2MiqEqDecl ++ tab)
      ([lkStrName2 "Eq" "rec", lkStrName1 "Eq", lkStrName2 "Eq" "refl"] ++ used) := by
  have hStep := wit_step_extra (lps := [lkStrName1 "u"]) (np := 2) (lkIt := v2MiqEqIt) hW
    (by t_kernel_rfl) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
    (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
    (by rw [wit_eq_rec_eq]; exact wit_name_ne (by t_kernel_rfl))
    hF1 (wit_eq_rec_eq ▸ hF2)
    (fun c hc => by
      simp only [v2MiqEqIt, List.mem_singleton] at hc; subst hc
      exact ⟨hF3, wit_name_ne (by t_kernel_rfl),
        by rw [wit_eq_rec_eq]; exact wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inr (by t_kernel_rfl))
    (fun lkenv' ni hIndF hCtF _ _ => by
      have hIndEq : lkenv'.find? (lkStrName1 "Eq") = some (.inductInfo
          { toConstantVal := ⟨lkStrName1 "Eq", [lkStrName1 "u"], v2MiqEqIt.type⟩, numParams := 2
          , numIndices := ni, all := [lkStrName1 "Eq"], ctors := [lkStrName2 "Eq" "refl"]
          , numNested := 0, isRec := true, isUnsafe := false, isReflexive := false }) := hIndF
      have hCt0 := hCtF 0
        { name := lkStrName2 "Eq" "refl"
        , type := .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
            (.forallE (lkStrName1 "a") (.bvar 0)
              (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")]) (.bvar 1))
                (.bvar 0)) (.bvar 0)) .default) .default } rfl
      refine ⟨?_, fun iv h => by rw [hIndEq] at h; cases h; rfl,
        fun cv h rv => by rw [hCt0] at h; cases h; intro hc; cases hc⟩
      unfold lkQuotCheckEqTypePure
      rw [hIndEq]; dsimp only
      rw [wit_eq_ty_eqv, ite_eq_left rfl, hCt0]
      exact wit_eq_refl_ty_eqv)
  dsimp only at hStep
  rw [wit_eq_rec_eq, wit_eq_is_nat_false, wit_eq_decl_refl_true, wit_eq_is_eq_true,
    Bool.or_false, Bool.false_or] at hStep
  exact hStep

private theorem wit_step_defThm {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} {d : LkDecl} {nm : LkName}
    (hW : witOk ds hasNat hasEqRefl hasEq tab used)
    (hChk : v2PiLitCheckDecl tab d = true)
    (hNm : (∀ dv, d = .defnDecl dv → dv.toConstantVal.name = nm) ∧
           (∀ tv, d = .thmDecl tv → tv.toConstantVal.name = nm))
    (hFresh : nm ∉ used)
    (hNoRfD : v2MiqDeclDeclaresEqRefl d = false)
    (hNoHook : ∀ s ∈ [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName],
      lkNameToVName nm ≠ s) :
    witOk (ds ++ [d]) hasNat hasEqRefl hasEq (v2PiLitDeclEntries tab d ++ tab) (nm :: used) := by
  obtain ⟨budSub, bud, oc, lkenv, env, _, htr, hfr, hle0, hqi0, hNat0, hNoRf0, hTab0, hEq0,
    hUnused0, hCont0⟩ := hW
  have hAbs : lkenv.find? nm = none := hUnused0 nm hFresh
  have hCase : ∃ ci : LkConstInfo, ci.name = nm ∧
      ((∀ dv, d = .defnDecl dv → ci = .defnInfo dv) ∧
       (∀ tv, d = .thmDecl tv → ci = .thmInfo tv)) := by
    cases d with
    | defnDecl dv =>
      exact ⟨.defnInfo dv, hNm.1 dv rfl,
        ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩⟩
    | thmDecl tv =>
      exact ⟨.thmInfo tv, hNm.2 tv rfl,
        ⟨(fun _ h => by cases h), (fun _ h => by injection h with h; subst h; rfl)⟩⟩
    | _ => simp [v2PiLitCheckDecl] at hChk
  obtain ⟨ci, hCiNm, hCi⟩ := hCase
  let lkenv' : LkEnv := { lkenv with constants := (ci.name, ci) :: lkenv.constants }
  have hAdd : lkenv.addConst ci = some lkenv' := by
    unfold LkEnv.addConst LkEnv.contains; simp [hCiNm, hAbs, lkenv']
  have hHooks : (∀ dv ty' val', d = .defnDecl dv →
      RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
        dv.toConstantVal.levelParams.length ty' val')) ∧
    (∀ tv ty' val', d = .thmDecl tv →
      RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name)
        tv.toConstantVal.levelParams.length ty' val')) := by
    have hAux : ∀ {v : VName}, v = lkNameToVName nm →
        (v ≠ vNameEq ∧ v ≠ vNameIff ∧ v ≠ vNameNonempty ∧ v ≠ vNameQuot ∧ v ≠ vNameQuotMk ∧
         v ≠ stdFalseName) := fun hv => by
      subst hv
      exact ⟨hNoHook _ (by simp), hNoHook _ (by simp), hNoHook _ (by simp),
        hNoHook _ (by simp), hNoHook _ (by simp), hNoHook _ (by simp)⟩
    refine ⟨fun dv ty' val' hd => ?_, fun tv ty' val' hd => ?_⟩
    · have ⟨h1, h2, h3, h4, h5, h6⟩ := hAux (congrArg lkNameToVName (hNm.1 dv hd))
      exact ⟨fun hm => absurd (List.mem_singleton.mp hm).symm h1,
        fun hm => absurd (List.mem_singleton.mp hm).symm h2,
        fun hm => absurd (List.mem_singleton.mp hm).symm h3,
        fun hm => absurd (List.mem_singleton.mp hm).symm h4,
        fun hm => absurd (List.mem_singleton.mp hm).symm h5,
        fun hm => absurd (List.mem_singleton.mp hm).symm h6⟩
    · have ⟨h1, h2, h3, h4, h5, h6⟩ := hAux (congrArg lkNameToVName (hNm.2 tv hd))
      exact ⟨fun hm => absurd (List.mem_singleton.mp hm).symm h1,
        fun hm => absurd (List.mem_singleton.mp hm).symm h2,
        fun hm => absurd (List.mem_singleton.mp hm).symm h3,
        fun hm => absurd (List.mem_singleton.mp hm).symm h4,
        fun hm => absurd (List.mem_singleton.mp hm).symm h5,
        fun hm => absurd (List.mem_singleton.mp hm).symm h6⟩
  obtain ⟨budSub', bud', lkenvC', env', hwf', htr', hRel', hfr', hle', hLkD, hVD, hNat', hNoRf',
    hTab'⟩ :=
    v2PiLit_defThmStep_canonicalize htr (v2MiqLkEnvRel_refl lkenv) hfr hNat0 hNoRf0 hTab0 hChk hCi
      hHooks hAdd
  have hqiC' : lkenvC'.quotInit = false := hRel'.1.symm.trans hqi0
  have hNatC' : v2MiqNatInv hasNat budSub' env' lkenvC' := fun hN => by
    obtain ⟨hC, hB, iv0, hIv⟩ := hNat' hN
    exact ⟨hC, hB, iv0, (hRel'.2.2.1 _ _ hIv).resolve_left fun ⟨_, h⟩ => by cases h⟩
  have hNoRfC' : v2MiqNoEqReflInv hasEqRefl lkenvC' := fun hF =>
    (hRel'.2.1 _).mp (hNoRf' (by rw [hF, hNoRfD]; rfl))
  have hUnusedC' : ∀ x, x ∉ nm :: used → lkenvC'.find? x = none := fun x hx => by
    rw [List.mem_cons, not_or] at hx
    refine (hRel'.2.1 x).mp ?_
    dsimp only [lkenv', LkEnv.find?]; rw [List.find?_cons, hCiNm]
    rw [beq_eq_false_iff_ne.mpr (Ne.symm hx.1)]; exact hUnused0 x hx.2
  have hEqC' : hasEq = true →
      lkQuotCheckEqTypePure lkenvC' = true ∧
      (∀ iv, lkenvC'.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]) ∧
      (∀ cv, lkenvC'.find? (lkStrName2 "Eq" "refl") = some cv → ∀ rv, cv ≠ .recInfo rv) := by
    intro hT; obtain ⟨hchk0, hCt0, hRf0⟩ := hEq0 hT
    have hPres0 : ∀ x c, lkenv.find? x = some c → lkenv'.find? x = some c := fun x c hf => by
      have hne : ci.name ≠ x := fun hEq => by rw [← hEq, hCiNm, hAbs] at hf; cases hf
      dsimp only [lkenv', LkEnv.find?]; rw [List.find?_cons, beq_eq_false_iff_ne.mpr hne]; exact hf
    have hEqNeNm : nm ≠ lkStrName1 "Eq" := fun hEq =>
      hNoHook vNameEq (by simp) (by rw [hEq]; rfl)
    have hRfNeNm : nm ≠ lkStrName2 "Eq" "refl" := fun hEq => by
      cases d with
      | defnDecl dv =>
        have h1 := hNm.1 dv rfl; simp only [v2MiqDeclDeclaresEqRefl] at hNoRfD
        rw [h1, hEq] at hNoRfD
        have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true := by
          t_kernel_rfl
        rw [ht] at hNoRfD; cases hNoRfD
      | thmDecl tv =>
        have h1 := hNm.2 tv rfl; simp only [v2MiqDeclDeclaresEqRefl] at hNoRfD
        rw [h1, hEq] at hNoRfD
        have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true := by
          t_kernel_rfl
        rw [ht] at hNoRfD; cases hNoRfD
      | _ => simp [v2PiLitCheckDecl] at hChk
    have hFindEq : lkenvC'.find? (lkStrName1 "Eq") = lkenv.find? (lkStrName1 "Eq") := by
      cases hf : lkenv.find? (lkStrName1 "Eq") with
      | none =>
        refine (hRel'.2.1 _).mp ?_
        dsimp only [lkenv', LkEnv.find?]
        rw [List.find?_cons, hCiNm, beq_eq_false_iff_ne.mpr hEqNeNm]
        exact hf
      | some c =>
        have h1 := hPres0 _ _ hf
        cases c with
        | recInfo _ =>
          unfold lkQuotCheckEqTypePure at hchk0; rw [hf] at hchk0; cases hchk0
        | _ => exact (hRel'.2.2.1 _ _ h1).resolve_left fun ⟨_, h⟩ => by cases h
    have hFindRf :
        lkenvC'.find? (lkStrName2 "Eq" "refl") = lkenv.find? (lkStrName2 "Eq" "refl") := by
      cases hf : lkenv.find? (lkStrName2 "Eq" "refl") with
      | none =>
        refine (hRel'.2.1 _).mp ?_
        dsimp only [lkenv', LkEnv.find?]
        rw [List.find?_cons, hCiNm, beq_eq_false_iff_ne.mpr hRfNeNm]
        exact hf
      | some c =>
        have h1 := hPres0 _ _ hf
        exact (hRel'.2.2.1 _ _ h1).resolve_left fun ⟨rv, h⟩ => hRf0 c hf rv h
    refine ⟨?_, fun iv h => hCt0 iv (hFindEq ▸ h), fun cv h => hRf0 cv (hFindRf ▸ h)⟩
    unfold lkQuotCheckEqTypePure at hchk0 ⊢
    rw [hFindEq]
    cases hfE : lkenv.find? (lkStrName1 "Eq") with
    | none => rw [hfE] at hchk0; cases hchk0
    | some ciE =>
      rw [hfE] at hchk0; cases ciE with
      | inductInfo iv =>
        dsimp only at hchk0 ⊢
        have hCts := hCt0 iv hfE
        rw [hCts] at hchk0 ⊢
        cases hlps : iv.toConstantVal.levelParams with
        | nil => rw [hlps] at hchk0; cases hchk0
        | cons uEq tl =>
          cases tl with
          | cons _ _ => rw [hlps] at hchk0; cases hchk0
          | nil =>
            simp only [hlps] at hchk0 ⊢
            split at hchk0
            · rename_i heqv; rw [ite_eq_left heqv, hFindRf]; exact hchk0
            · cases hchk0
      | _ => cases hchk0
  refine ⟨budSub', bud', oc, lkenvC', env', hwf', htr', hfr', Spec.VEnv.le_trans hle0 hle',
    hqiC', hNatC', hNoRfC', hTab', hEqC', hUnusedC', ?_⟩
  intro x hx; rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hOld | rfl
  · obtain ⟨hCL, hCV⟩ := hCont0 x hOld
    exact ⟨lkEnvContainsDecl_mono_of_vEnv_le htr hle' hfr' hCL, vEnvContainsDecl_mono_le hle' hCV⟩
  · exact ⟨hLkD, hVD⟩

private theorem wit_noHook_of_check {nm : LkName}
    (h : [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName].all
      (fun s => !v2All5ZeroHypVNameEq (lkNameToVName nm) s) = true) :
    ∀ s ∈ [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName],
      lkNameToVName nm ≠ s := fun s hs =>
  v2All5ZeroHypVNameEq_ne (Bool.eq_false_iff.mpr (by
    have h1 := List.all_eq_true.mp h s hs; simp at h1; exact fun hc => by rw [hc] at h1; cases h1))

private theorem wit_step_false {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} (hW : witOk ds hasNat hasEqRefl hasEq tab used)
    (hF1 : lkStrName1 "False" ∉ used) (hF2 : lkStrName2 "False" "rec" ∉ used) :
    witOk (ds ++ [v2All5ZeroHypFalseDecl]) hasNat hasEqRefl hasEq
      (v2PiLitIndEntries v2All5ZeroHypFalseDecl ++ tab)
      ([lkStrName2 "False" "rec", lkStrName1 "False"] ++ used) :=
  wit_step_base (lps := []) (np := 0) (lkIt := v2All5ZeroHypFalseIt) hW (by t_kernel_rfl) .nil .nil
    (wit_name_ne (by t_kernel_rfl)) hF1 hF2 (fun _ h => by cases h) (by t_kernel_rfl)
    (by t_kernel_rfl) (by t_kernel_rfl)

private theorem wit_step_nat {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} (hW : witOk ds hasNat hasEqRefl hasEq tab used)
    (hF1 : lkStrName1 "Nat" ∉ used) (hF2 : lkStrName2 "Nat" "rec" ∉ used)
    (hF3 : lkStrName2 "Nat" "zero" ∉ used) (hF4 : lkStrName2 "Nat" "succ" ∉ used) :
    witOk (ds ++ [v2MiqNatDecl]) true hasEqRefl hasEq (v2PiLitIndEntries v2MiqNatDecl ++ tab)
      ([lkStrName2 "Nat" "rec", lkStrName1 "Nat", lkStrName2 "Nat" "zero",
        lkStrName2 "Nat" "succ"] ++ used) := by
  have hEx : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl [] 0 [v2MiqNatIt] false) = true := by
    unfold v2MiqExtraIndDecl
    rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqNatIt] false) = true by t_kernel_rfl]
    simp
  have h := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqNatIt) hW hEx .nil
    (by
      simp only [v2MiqNatIt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, and_true, List.nodup_nil]
      exact wit_name_ne (by t_kernel_rfl))
    (wit_name_ne (by t_kernel_rfl)) hF1 hF2
    (fun c hc => by
      simp only [v2MiqNatIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨hF3, wit_name_ne (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl)⟩
      · exact ⟨hF4, wit_name_ne (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by
      rw [hF, show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl]
        at hOr; cases hOr)
  dsimp only at h
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqNatIt] false) = true by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
    Bool.or_true, Bool.or_false, Bool.or_false] at h
  exact h

private theorem wit_step_string {ds : List LkDecl} {hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} (hW : witOk ds true hasEqRefl hasEq tab used)
    (hF1 : lkStrName1 "String" ∉ used) (hF2 : lkStrName2 "String" "rec" ∉ used)
    (hF3 : lkStrName2 "String" "mk" ∉ used) :
    witOk (ds ++ [v2MiqStringDecl]) true hasEqRefl hasEq (v2PiLitIndEntries v2MiqStringDecl ++ tab)
      ([lkStrName2 "String" "rec", lkStrName1 "String", lkStrName2 "String" "mk"] ++ used) := by
  have hEx : v2MiqExtraIndDecl true hasEqRefl (.inductDecl [] 0 [v2MiqStringIt] false) = true := by
    unfold v2MiqExtraIndDecl
    rw [show v2MiqIsCanonStringDecl (.inductDecl [] 0 [v2MiqStringIt] false) = true by t_kernel_rfl]
    simp
  have h := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqStringIt) hW hEx .nil
    (by simp [v2MiqStringIt]) (wit_name_ne (by t_kernel_rfl)) hF1 hF2
    (fun c hc => by
      simp only [v2MiqStringIt, List.mem_singleton] at hc; subst hc
      exact ⟨hF3, wit_name_ne (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by
      rw [hF, show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by
        t_kernel_rfl] at hOr; cases hOr)
  dsimp only at h
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    Bool.or_false, Bool.or_false, Bool.or_false] at h
  exact h

private theorem wit_step_byteArray {ds : List LkDecl} {hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName} (hW : witOk ds true hasEqRefl hasEq tab used)
    (hF1 : lkStrName1 "ByteArray" ∉ used) (hF2 : lkStrName2 "ByteArray" "rec" ∉ used)
    (hF3 : lkStrName2 "ByteArray" "mk" ∉ used) :
    witOk (ds ++ [v2MiqByteArrayDecl]) true hasEqRefl hasEq
      (v2PiLitIndEntries v2MiqByteArrayDecl ++ tab)
      ([lkStrName2 "ByteArray" "rec", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"] ++
        used) := by
  have hEx :
      v2MiqExtraIndDecl true hasEqRefl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = true := by
    unfold v2MiqExtraIndDecl
    rw [show v2MiqIsCanonByteArrayDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = true by
      t_kernel_rfl]
    simp
  have h := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqByteArrayIt) hW hEx
    .nil (by simp [v2MiqByteArrayIt]) (wit_name_ne (by t_kernel_rfl)) hF1 hF2
    (fun c hc => by
      simp only [v2MiqByteArrayIt, List.mem_singleton] at hc; subst hc
      exact ⟨hF3, wit_name_ne (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by
      rw [hF, show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by
        t_kernel_rfl] at hOr; cases hOr)
  dsimp only at h
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by
      t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by t_kernel_rfl,
    Bool.or_false, Bool.or_false, Bool.or_false] at h
  exact h

private theorem wit_step_nbwp {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {tab : V2PiLitSymTab} {used : List LkName}
    (hW : witOk ds hasNat hasEqRefl hasEq tab used)
    (hDeps : v2LitHasNativeBinWpDepsTab tab = true)
    (hF1 : lkStrName1 "NativeBinWp" ∉ used)
    (hF2 : lkStrName2 "NativeBinWp" "rec" ∉ used)
    (hF3 : lkStrName2 "NativeBinWp" "mk_bv_unsat" ∉ used) :
    witOk (ds ++ [v2LitNativeBinWpDecl]) hasNat hasEqRefl hasEq
      (v2PiLitIndEntries v2LitNativeBinWpDecl ++ tab)
      ([lkStrName2 "NativeBinWp" "rec", lkStrName1 "NativeBinWp",
        lkStrName2 "NativeBinWp" "mk_bv_unsat"] ++ used) := by
  let lkIt : LkInductiveType :=
    { name := lkStrName1 "NativeBinWp"
    , type := .forallE (lkStrName1 "sym") (.const (lkStrName1 "String") [])
        (.forallE (lkStrName1 "b0") (.const (lkStrName1 "ByteArray") [])
          (.forallE (lkStrName1 "b1") (.const (lkStrName1 "ByteArray") [])
            (.forallE (lkStrName1 "w") (.const (lkStrName1 "UInt64") []) (.sort .zero) .default)
            .default) .default) .default
    , ctors := [{ name := lkStrName2 "NativeBinWp" "mk_bv_unsat"
                , type := kwPinWpCtorType kissatWorkCap8K }] }
  have hDeclEq : v2LitNativeBinWpDecl = .inductDecl [] 0 [lkIt] false := rfl
  have hInd : v2PiLitIsNativeBinWpDecl (.inductDecl [] 0 [lkIt] false) = true := by
    dsimp only [lkIt, kwPinWpCtorType]
    generalize KissatWitness.kissatUnsatProgNat = pN
    generalize KissatWitness.kissatFuelNat = fN
    t_kernel_rfl
  obtain ⟨budSub, bud, oc, lkenv, env, _, htr, hfr, hle0, hqi0, hNat0, hNoRf0, hTab0, hEq0,
    hUnused0, hCont0⟩ := hW
  have hIndAbs : lkenv.find? lkIt.name = none := hUnused0 _ hF1
  have hRecEq : vNameToLkName (lkNameToVName lkIt.name).mkRec = lkStrName2 "NativeBinWp" "rec" := by
    t_kernel_rfl
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none :=
    hRecEq ▸ hUnused0 _ hF2
  have hCtAbs : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none := fun c hc => by
    simp only [lkIt, List.mem_singleton] at hc; subst hc; exact hUnused0 _ hF3
  obtain ⟨params, indices, resLvl, vCtors, hParLen, _, _, hIndTr, hS1, _, _, hCtorTr, hS3Of⟩ :=
    v2PiLit_nbwp_specs (budSub := budSub) (env := env) (lkenv := lkenv) hInd hDeps hTab0
      hIndAbs hRecAbs
  have hPar0 : params = [] := List.eq_nil_of_length_eq_zero hParLen
  subst hPar0
  have hCtNd : (lkIt.ctors.map LkConstructor.name).Nodup := by simp [lkIt]
  have hCtVNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup := by simp [lkIt]
  have hFreshCt : ∀ c ∈ lkIt.ctors, c.name ∉ used ∧ c.name ≠ lkIt.name ∧
      c.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec := fun c hc => by
    simp only [lkIt, List.mem_singleton] at hc; subst hc
    exact ⟨hF3, wit_name_ne (by t_kernel_rfl),
      by rw [hRecEq]; exact wit_name_ne (by t_kernel_rfl)⟩
  have hCtAbsV : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec := fun c hc =>
    ⟨hCtAbs c hc, fun h => (hFreshCt c hc).2.1 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1),
      fun h => (hFreshCt c hc).2.2 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1)⟩
  have hS3 := hS3Of true false false hCtVNd hCtAbsV (fun h => by cases h)
  have hStep := wit_step_ind_at htr hfr hle0 hqi0 hNat0 hNoRf0 hTab0 hEq0 hUnused0 hCont0 .nil hCtNd
    (by rw [hRecEq]; exact wit_name_ne (by t_kernel_rfl)) hF1 (hRecEq ▸ hF2) hFreshCt
    (Or.inl (by t_kernel_rfl)) (fun h => by simp [v2MiqIsCanonNatDecl, lkIt] at h)
    hIndTr hS1 hCtorTr hS3 (fun _ _ _ hOr hF => by
      simp only [List.length_nil] at hOr
      rw [hF, show v2MiqIsCanonEqDecl (.inductDecl [] 0 [lkIt] false) = false by rfl] at hOr
      cases hOr)
  dsimp only [List.length_nil] at hStep
  rw [hRecEq, show v2MiqIsCanonNatDecl (.inductDecl [] 0 [lkIt] false) = false by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [lkIt] false) = false by t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [lkIt] false) = false by rfl,
    Bool.or_false, Bool.or_false, Bool.or_false] at hStep
  exact hDeclEq.symm ▸ hStep

private theorem wit_step_kissat15_prelude :
    ∃ tab used,
      witOk v2LitKissatFullPreludeDecls true true true tab used ∧
      (∀ nm, nm ∈ [lkStrName1 "Quot", lkStrName2 "Quot" "mk", lkStrName2 "Quot" "lift",
        lkStrName2 "Quot" "ind", lkStrName1 "kissat_unsat_ok"] → nm ∉ used) ∧
      v2PiLitCheckDecl tab v2LitKissatUnsatOkDecl = true := by
  have h1 := wit_step_false witOk_empty (by simp) (by simp)
  have h2 := wit_step_nat h1 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
  have h3 := wit_step_string h2 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  have h4 := wit_step_defThm (d := v2PiUInt64Decl) (nm := lkStrName1 "UInt64") h3
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h5 := wit_step_byteArray h4 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  have h6 := wit_step_eq h5 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  have h7 := wit_step_defThm (d := v2LitCharDecl) (nm := lkStrName1 "Char") h6
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h8 := wit_step_defThm (d := v2LitCharOfNatDecl) (nm := lkStrName2 "Char" "ofNat") h7
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h9 := wit_step_defThm (d := v2LitListDecl) (nm := lkStrName1 "List") h8
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h10 := wit_step_defThm (d := v2LitListNilDecl) (nm := lkStrName2 "List" "nil") h9
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h11 := wit_step_defThm (d := v2LitListConsDecl) (nm := lkStrName2 "List" "cons") h10
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h12 := wit_step_defThm (d := v2LitStringOfListDecl) (nm := lkStrName2 "String" "ofList") h11
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h13 := wit_step_nbwp h12 (by t_kernel_rfl)
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
  have h14 := wit_step_defThm (d := v2LitEvalNativeBinRcDecl) (nm := lkStrName1 "evalNativeBinRc")
    h13 (by unfold v2LitNativeBinWpDecl kwPinWpCtorType
            generalize KissatWitness.kissatUnsatProgNat = pN
            generalize KissatWitness.kissatFuelNat = fN; t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h15 := wit_step_defThm (d := v2LitBvSolveRcDecl) (nm := lkStrName1 "bvSolveRc")
    h14 (by unfold v2LitNativeBinWpDecl kwPinWpCtorType
            generalize KissatWitness.kissatUnsatProgNat = pN
            generalize KissatWitness.kissatFuelNat = fN; t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  refine ⟨_, _, h15, ?_, ?_⟩
  · intro nm hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl <;> exact wit_not_mem (by t_kernel_rfl)
  · unfold v2LitNativeBinWpDecl v2LitKissatUnsatOkDecl kwPinWpCtorType
    generalize KissatWitness.kissatUnsatProgNat = pN
    generalize KissatWitness.kissatFuelNat = fN
    t_kernel_rfl

/-! ## 3. Public Constructive `SfBytesSoundDeclContainsCastB8` + 12-Pin Witnesses & 0-Hyp Master -/

public section

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on `v2LitNatStrLksfBytes`
(`[False, Nat, String, UInt64 := Nat, Char, Char.ofNat, List.{u}, List.nil.{u}, List.cons.{u},
String.ofList, Eq.{u}, litNatDef, litStrDef, litReflThm]`)! -/
theorem v2Lit_natStr_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2LitNatStrLksfBytes := by
  refine ⟨[v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2PiUInt64Decl,
    v2LitCharDecl, v2LitCharOfNatDecl, v2LitListDecl, v2LitListNilDecl, v2LitListConsDecl,
    v2LitStringOfListDecl, v2MiqEqDecl, v2LitNatDefDecl, v2LitStrDefDecl, v2LitReflThmDecl],
    v2Lit_natStr_decode, ?_⟩
  have h1 := wit_step_false witOk_empty (by simp) (by simp)
  have h2 := wit_step_nat h1 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
  have h3 := wit_step_string h2 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  have h4 := wit_step_defThm (d := v2PiUInt64Decl) (nm := lkStrName1 "UInt64") h3
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h5 := wit_step_defThm (d := v2LitCharDecl) (nm := lkStrName1 "Char") h4
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h6 := wit_step_defThm (d := v2LitCharOfNatDecl) (nm := lkStrName2 "Char" "ofNat") h5
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h7 := wit_step_defThm (d := v2LitListDecl) (nm := lkStrName1 "List") h6
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h8 := wit_step_defThm (d := v2LitListNilDecl) (nm := lkStrName2 "List" "nil") h7
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h9 := wit_step_defThm (d := v2LitListConsDecl) (nm := lkStrName2 "List" "cons") h8
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h10 := wit_step_defThm (d := v2LitStringOfListDecl) (nm := lkStrName2 "String" "ofList") h9
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h11 := wit_step_eq h10 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  have h12 := wit_step_defThm (d := v2LitNatDefDecl) (nm := lkStrName1 "litNatDef") h11
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h13 := wit_step_defThm (d := v2LitStrDefDecl) (nm := lkStrName1 "litStrDef") h12
    (by t_kernel_rfl)
    ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  have h14 := wit_step_defThm (d := v2LitReflThmDecl) (nm := lkStrName1 "litReflThm") h13
    (by t_kernel_rfl)
    ⟨(fun _ h => by cases h), (fun _ h => by injection h with h; subst h; rfl)⟩
    (wit_not_mem (by t_kernel_rfl)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  exact witOk_to_sound h14

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on the COMPLETE 15-declaration
`v2LitKissatFullPreludeLksfBytes`! -/
theorem v2Lit_kissatFullPrelude_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2LitKissatFullPreludeLksfBytes := by
  obtain ⟨_, _, h15, _, _⟩ := wit_step_kissat15_prelude
  exact ⟨v2LitKissatFullPreludeDecls, v2Lit_kissatFullPrelude_decode, witOk_to_sound h15⟩

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on the COMPLETE 15-declaration prelude +
accepted `.quotDecl` (`v2LitKissatFullPreludeQuotLksfBytes`)! -/
theorem v2Lit_kissatFullPreludeQuot_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2LitKissatFullPreludeQuotLksfBytes := by
  obtain ⟨_, _, h15, hFr, _⟩ := wit_step_kissat15_prelude
  exact ⟨v2LitKissatFullPreludeDecls ++ [.quotDecl], v2Lit_kissatFullPreludeQuot_decode,
    witOk_finish_quot h15 (hFr _ (by simp)) (hFr _ (by simp)) (hFr _ (by simp))
      (hFr _ (by simp))⟩

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on the COMPLETE 15-declaration prelude +
`kissat_unsat_ok` theorem (`v2LitKissatFull16LksfBytes`)! -/
theorem v2Lit_kissatFull16_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2LitKissatFull16LksfBytes := by
  obtain ⟨_, _, h15, hFr, hChk16⟩ := wit_step_kissat15_prelude
  have h16 := wit_step_defThm (d := v2LitKissatUnsatOkDecl) (nm := lkStrName1 "kissat_unsat_ok")
    h15 hChk16 ⟨(fun _ h => by cases h), (fun _ h => by injection h with h; subst h; rfl)⟩
    (hFr _ (by simp)) (by t_kernel_rfl) (wit_noHook_of_check (by t_kernel_rfl))
  exact ⟨v2LitKissatFullPreludeDecls ++ [v2LitKissatUnsatOkDecl], v2Lit_kissatFull16_decode,
    witOk_to_sound h16⟩

/-- Exact 12-pin certification of `lkenvKissatStrLit` (containing every declared constant of
`v2LitKissatFullPreludeDecls` (`LkEnvContainsDecl`) and passing all 12 `mv_kissat_cic` pins
`lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20)`!). -/
theorem v2Lit_kissatFullPrelude_lkenv_pins :
    (∀ d ∈ v2LitKissatFullPreludeDecls, LkEnvContainsDecl lkenvKissatStrLit d) ∧
    lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20) := by
  refine ⟨fun d hd => ?_, lkenvKissatStrLit_passes_pins⟩
  have hFindOfMem : ∀ {lkenv : LkEnv} {nm : LkName},
      nm ∈ lkenv.constants.map Prod.fst → ∃ ci, lkenv.find? nm = some ci := by
    intro lkenv nm h; unfold LkEnv.find?
    rcases lkenv with ⟨cs, qi⟩; dsimp only at h ⊢
    induction cs with
    | nil => cases h
    | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | htl
      · exact ⟨hd.2, by simp⟩
      · simp only [List.find?_cons]
        cases hd.1 == nm
        · exact ih htl
        · exact ⟨hd.2, rfl⟩
  have hKeys : lkenvKissatStrLit.constants.map Prod.fst =
      [lkStrName1 "bvSolveRc", lkStrName1 "evalNativeBinRc", lkStrName2 "NativeBinWp" "rec",
       lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "NativeBinWp",
       lkStrName2 "String" "ofList", lkStrName2 "List" "cons", lkStrName2 "List" "nil",
       lkStrName1 "List", lkStrName2 "Char" "ofNat", lkStrName1 "Char",
       lkStrName2 "Eq" "rec", lkStrName2 "Eq" "refl", lkStrName1 "Eq",
       lkStrName2 "ByteArray" "rec", lkStrName2 "ByteArray" "mk", lkStrName1 "ByteArray",
       lkStrName1 "UInt64", lkStrName2 "String" "rec", lkStrName2 "String" "mk",
       lkStrName1 "String", lkStrName2 "Nat" "rec", lkStrName2 "Nat" "succ",
       lkStrName2 "Nat" "zero", lkStrName1 "Nat", lkStrName2 "False" "rec",
       lkStrName1 "False"] := by
    simp only [lkenvKissatStrLit, UnivKissatGEnvTrEnv.lkenvKissat6,
      UnivKissatGEnvTrEnv.lkenvKissat5, UnivKissatGEnvTrEnv.lkenvKissat4,
      UnivKissatGEnvTrEnv.lkenvKissat3, UnivKissatGEnvTrEnv.lkenvKissat2,
      UnivKissatGEnvTrEnv.lkenvKissat1, UnivV2LiveKissatToCicWitEnv.we_renameCtor1XtoA,
      List.map_append, List.map_cons, List.map_nil]
    rfl
  simp only [v2LitKissatFullPreludeDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    (intro nm hnm; simp only [lkDeclDeclaredNames, v2All5ZeroHypFalseDecl, v2All5ZeroHypFalseIt,
      v2MiqNatDecl, v2MiqNatIt, v2MiqStringDecl, v2MiqStringIt, v2PiUInt64Decl,
      v2MiqByteArrayDecl, v2MiqByteArrayIt, v2MiqEqDecl, v2MiqEqIt, v2LitCharDecl,
      v2LitCharOfNatDecl, v2LitListDecl, v2LitListNilDecl, v2LitListConsDecl,
      v2LitStringOfListDecl, v2LitNativeBinWpDecl, v2LitEvalNativeBinRcDecl, v2LitBvSolveRcDecl,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hnm;
      rcases hnm with rfl | rfl | rfl | rfl <;>
        exact hFindOfMem (by rw [hKeys]; simp [lkStrName2, lkStrName1]))

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis Arch-Free Soundness + 12-Pin + Domain Master
Witness (`v2PiLit_archFree_sound_zero_hyp_witness`, `raw & whnf isForall = false`):**
certifies (with ZERO binders!) decode, domain membership in
`lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes`, constructive
`SfBytesSoundDeclContainsCastB8`, AND `lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs
kissatWorkCap8K 20)` across:
1. COMPLETE 15-declaration `v2LitKissatFullPreludeLksfBytes`,
2. COMPLETE 15-declaration prelude + accepted `.quotDecl` (`v2LitKissatFullPreludeQuotLksfBytes`),
3. COMPLETE 15-declaration prelude + `kissat_unsat_ok` (`v2LitKissatFull16LksfBytes`),
4. `v2LitNatStrLksfBytes` (`.lit (.natVal 42)` & `.lit (.strVal "ok")` post-inductive defs/thms)! -/
theorem v2PiLit_archFree_sound_zero_hyp_witness :
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitKissatFullPreludeLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2LitKissatFullPreludeLksfBytes ∧
    (∀ d ∈ v2LitKissatFullPreludeDecls, LkEnvContainsDecl lkenvKissatStrLit d) ∧
    lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20) ∧
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitKissatFullPreludeQuotLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2LitKissatFullPreludeQuotLksfBytes ∧
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitKissatFull16LksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2LitKissatFull16LksfBytes ∧
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitNatStrLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2LitNatStrLksfBytes :=
  ⟨v2Lit_kissatFullPrelude_dom, v2Lit_kissatFullPrelude_sound_constructive,
   v2Lit_kissatFullPrelude_lkenv_pins.1, v2Lit_kissatFullPrelude_lkenv_pins.2,
   v2Lit_kissatFullPreludeQuot_dom, v2Lit_kissatFullPreludeQuot_sound_constructive,
   v2Lit_kissatFull16_dom, v2Lit_kissatFull16_sound_constructive,
   v2Lit_natStr_dom, v2Lit_natStr_sound_constructive⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2PiLit_archFree_sound_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2PiLit_archFree_sound_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2PiLit_archFree_sound_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2PostIndLitWit OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2Lit_natStr_sound_constructive
#assert_std3 v2Lit_kissatFullPrelude_sound_constructive
#assert_std3 v2Lit_kissatFullPreludeQuot_sound_constructive
#assert_std3 v2Lit_kissatFull16_sound_constructive
#assert_std3 v2Lit_kissatFullPrelude_lkenv_pins
#assert_std3 v2PiLit_archFree_sound_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWit
