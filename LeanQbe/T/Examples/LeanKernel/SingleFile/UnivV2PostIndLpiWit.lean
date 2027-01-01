/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 8:
  Constructive Pure `SfBytesSoundDeclContainsCastB8` Witness (`SingleFile/UnivV2PostIndLpiWit`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

Constructively proves **`v2Lpi_fullDemo_sound_constructive : SfBytesSoundDeclContainsCastB8
v2LpiFullDemoLksfBytes`** (19-rule `CastB` `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`,
`VEnv.empty.LE`, consistency, AND full declaration containment across all 20 declarations:
`[False, Nat, String, ByteArray, Eq.{u}, .quotDecl]` + all 14 post-inductive LPI defs & thms
exercising nested `.letE`/zeta, `.proj "ByteArray" 0` + projection iota, `Nat.rec` + `natAdd 2 3 =
5`, `Eq.rec` + iota, `Quot.lift` reduction, `eta`, and `proofIrrel`!), plus compile-time
`MetaM`-verified 0-hyp arch-free witness **`v2PiLpi_archFree_sound_zero_hyp_witness`**.
-/

set_option autoImplicit false

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLpiWit leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiWit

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitTc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiTcBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanonBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanon

/-! ## 1. Pure Compositional Witness State & List Helpers -/

private def witOk (ds : List LkDecl) (hasNat hasEqRefl hasEq hasQuot : Bool)
    (st : V2PiLpiSymTab) (used : List LkName) : Prop :=
  ∃ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv lkenvC : LkEnv) (env : Spec.VEnv),
    WFStd3CastB (fun k => k ≤ 8) budSub bud env oc ∧
    TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC ∧
    v2PiLpiLkEnvRel lkenv lkenvC ∧
    EnvFreshAligned lkenvC env ∧ Spec.VEnv.empty.LE env ∧
    lkenv.quotInit = hasQuot ∧
    v2MiqNatInv hasNat budSub env lkenv ∧
    v2MiqNoEqReflInv hasEqRefl lkenv ∧
    v2PiLpiSymTabInv st budSub env lkenvC ∧
    v2PiLpiQuotBudInv lkenv budSub env ∧
    (hasEq = true → lkQuotCheckEqTypePure lkenv = true) ∧
    (∀ nm, nm ∉ used → lkenv.find? nm = none) ∧
    (∀ d ∈ ds, LkEnvContainsDecl lkenvC d ∧ VEnvContainsDecl env d)

private theorem witOk_empty :
    witOk [] false false false false ((false, false, false, false), []) [] :=
  ⟨VBudget.empty, VBudget.empty, (fun _ _ _ _ _ _ => False), {}, {}, Spec.VEnv.empty,
   WFStd3CastB.empty rfl (fun _ _ h => h), trEnvCastB_empty rfl (fun _ _ h => h),
   v2PiLpiLkEnvRel_refl_noEq rfl, envFreshAligned_empty, Spec.VEnv.le_refl _, rfl,
   (fun h => by cases h), (fun _ => rfl),
   ⟨(fun _ h => nomatch h), (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h)⟩,
   (fun h => by cases h), (fun h => by cases h), (fun _ _ => rfl), (fun _ h => nomatch h)⟩

private theorem witOk_to_sound {ds : List LkDecl} {hasNat hasEqRefl hasEq hasQuot : Bool}
    {st : V2PiLpiSymTab} {used : List LkName}
    (h : witOk ds hasNat hasEqRefl hasEq hasQuot st used) :
    SfStreamSoundDeclContainsCastB8 ds := by
  obtain ⟨budSub, bud, oc, _, lkenvC, env, hwf, htr, _, hfr, hle, _, _, _, _, _, _, _, hcont⟩ := h
  exact ⟨budSub, bud, oc, lkenvC, env, hwf, htr, hfr, hle,
    fun hF => wfStd3CastB_consistent_bounded hwf hF, hcont⟩

private theorem wit_name_ne {a b : LkName} (h : v2All5ZeroHypNameEq a b = false) : a ≠ b :=
  fun he => by
    subst he
    have ht : ∀ n : LkName, v2All5ZeroHypNameEq n n = true := by
      intro n; induction n with
      | anonymous => rfl
      | str p s ih =>
        simp only [v2All5ZeroHypNameEq, Bool.and_eq_true]
        exact ⟨ih, by simp⟩
      | num p k ih => simp [v2All5ZeroHypNameEq, ih]
    rw [ht] at h; cases h

private theorem wit_not_mem {a : LkName} {xs : List LkName}
    (h : xs.any (v2All5ZeroHypNameEq a) = false) : a ∉ xs := fun hm => by
  have hall := List.any_eq_false.mp h a hm
  exact wit_name_ne (Bool.eq_false_iff.mpr hall) rfl

private theorem wit_list_find_append_none {xs ys : List (LkName × LkConstInfo)} {nm : LkName}
    (hx : xs.find? (fun p => p.1 == nm) = none) (hy : ys.find? (fun p => p.1 == nm) = none) :
    (xs ++ ys).find? (fun p => p.1 == nm) = none := by
  induction xs with
  | nil => exact hy
  | cons p ps ih =>
    simp only [List.find?_cons] at hx
    cases hb : (p.1 == nm) with
    | true => simp [hb] at hx
    | false => rw [hb] at hx; simp only [List.cons_append, List.find?_cons, hb]; exact ih hx

private theorem wit_list_find_append_some_l {xs ys : List (LkName × LkConstInfo)} {nm : LkName}
    {q : LkName × LkConstInfo} (hx : xs.find? (fun p => p.1 == nm) = some q) :
    (xs ++ ys).find? (fun p => p.1 == nm) = some q := by
  induction xs with
  | nil => cases hx
  | cons p ps ih =>
    simp only [List.find?_cons] at hx
    cases hb : (p.1 == nm) with
    | true => rw [hb] at hx; simp only [List.cons_append, List.find?_cons, hb]; exact hx
    | false => rw [hb] at hx; simp only [List.cons_append, List.find?_cons, hb]; exact ih hx

private theorem wit_list_find_append_some_r {xs ys : List (LkName × LkConstInfo)} {nm : LkName}
    {q : LkName × LkConstInfo} (hx : xs.find? (fun p => p.1 == nm) = none)
    (hy : ys.find? (fun p => p.1 == nm) = some q) :
    (xs ++ ys).find? (fun p => p.1 == nm) = some q := by
  induction xs with
  | nil => exact hy
  | cons p ps ih =>
    simp only [List.find?_cons] at hx
    cases hb : (p.1 == nm) with
    | true => simp [hb] at hx
    | false => rw [hb] at hx; simp only [List.cons_append, List.find?_cons, hb]; exact ih hx

private theorem wit_ctors_find_idx (lps : List LkName) (lkIt : LkInductiveType) (np : Nat)
    (hNd : (lkIt.ctors.map LkConstructor.name).Nodup) :
    let mkC := fun (i : Nat) (c : LkConstructor) =>
      (c.name, LkConstInfo.ctorInfo
        { toConstantVal := ⟨c.name, lps, c.type⟩, induct := lkIt.name, cidx := i
        , numParams := np, numFields := 0, isUnsafe := false })
    let cPairs := lkIt.ctors.zipIdx.map fun p => mkC p.2 p.1
    (∀ (i : Nat) (c : LkConstructor), lkIt.ctors[i]? = some c →
      cPairs.find? (fun p => p.1 == c.name) = some (mkC i c)) ∧
    (∀ (nm : LkName), (∀ c ∈ lkIt.ctors, c.name ≠ nm) →
      cPairs.find? (fun p => p.1 == nm) = none) := by
  intro mkC cPairs
  have hgo : ∀ (cs : List LkConstructor) (base : Nat),
      (cs.map LkConstructor.name).Nodup →
      (∀ (i : Nat) (c : LkConstructor), cs[i]? = some c →
        ((cs.zipIdx base).map fun p => mkC p.2 p.1).find? (fun p => p.1 == c.name) =
          some (mkC (base + i) c)) ∧
      (∀ (nm : LkName), (∀ c ∈ cs, c.name ≠ nm) →
        ((cs.zipIdx base).map fun p => mkC p.2 p.1).find? (fun p => p.1 == nm) = none) := by
    intro cs; induction cs with
    | nil => intro _ _; exact ⟨(fun _ _ h => by cases h), (fun _ _ => rfl)⟩
    | cons c0 tl ih =>
      intro base hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ih1, ih2⟩ := ih (base + 1) hnd.2
      refine ⟨fun i c hg => ?_, fun nm hne => ?_⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
          simp [List.zipIdx_cons, mkC]
        | succ k =>
          simp only [List.getElem?_cons_succ] at hg
          have hmem : c ∈ tl := List.mem_of_getElem? hg
          have hne0 : c0.name ≠ c.name := fun he => hnd.1 (he ▸ List.mem_map_of_mem hmem)
          simp only [List.zipIdx_cons, List.map_cons, List.find?_cons, mkC,
            beq_eq_false_iff_ne.mpr hne0]
          have h1 := ih1 k c hg
          have hAr : base + 1 + k = base + (k + 1) := by omega
          simpa [mkC, hAr] using h1
      · simp only [List.zipIdx_cons, List.map_cons, List.find?_cons, mkC,
          beq_eq_false_iff_ne.mpr (hne c0 List.mem_cons_self)]
        exact ih2 nm fun c hc => hne c (List.mem_cons_of_mem _ hc)
  have ⟨h1, h2⟩ := hgo lkIt.ctors 0 hNd
  exact ⟨fun i c hg => by simpa [cPairs] using h1 i c hg, h2⟩

private theorem wit_nodup_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | a :: tl, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, wit_nodup_map hinj h.2⟩
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hm
    exact h.1 (hinj hEq ▸ hb)

private theorem wit_level_inst_wf {U U' : Nat} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U') : ∀ (l : VLevel), l.WF U → (l.inst ls).WF U' := by
  intro l; induction l with
  | zero => intro _; trivial
  | succ l ih => intro h; exact ih h
  | max a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
  | imax a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
  | param i =>
    intro _; simp only [VLevel.inst]
    cases hget : ls[i]? with
    | none => simp [List.getD, hget, VLevel.WF]
    | some l =>
      have hmem := List.mem_of_getElem? hget
      simpa [List.getD, hget] using hls l hmem

private theorem wit_expr_instL_levelWF {U U' : Nat} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U') : ∀ {e : VExpr}, e.LevelWF U → (e.instL ls).LevelWF U'
  | .bvar _, _ => trivial
  | .sort l, h => wit_level_inst_wf hls l h
  | .const _ us, h => by
    intro l hl; obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact wit_level_inst_wf hls l0 (h l0 hl0)
  | .app f a, ⟨hf, ha⟩ => ⟨wit_expr_instL_levelWF hls hf, wit_expr_instL_levelWF hls ha⟩
  | .lam d b, ⟨hd, hb⟩ => ⟨wit_expr_instL_levelWF hls hd, wit_expr_instL_levelWF hls hb⟩
  | .forallE d b, ⟨hd, hb⟩ => ⟨wit_expr_instL_levelWF hls hd, wit_expr_instL_levelWF hls hb⟩

private theorem wit_expr_instL_closedN {ls : List VLevel} :
    ∀ (e : VExpr) (n : Nat), e.ClosedN n → (e.instL ls).ClosedN n
  | .bvar _, _, h => h
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .app f a, n, ⟨hf, ha⟩ => ⟨wit_expr_instL_closedN f n hf, wit_expr_instL_closedN a n ha⟩
  | .lam d b, n, ⟨hd, hb⟩ =>
    ⟨wit_expr_instL_closedN d n hd, wit_expr_instL_closedN b (n + 1) hb⟩
  | .forallE d b, n, ⟨hd, hb⟩ =>
    ⟨wit_expr_instL_closedN d n hd, wit_expr_instL_closedN b (n + 1) hb⟩

private theorem wit_recWf_of_s13 {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor}
    (hcl : env.Closed) (hfr : EnvFreshAligned lkenv env) (hLpsNd : lps.Nodup)
    (hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) true false false false false) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
    (vd.recTypeExpr 0 vIt).WF lps.length 0 := by
  intro vIt vd
  obtain ⟨hOkNE, hResWf, hIndAbs, hRecAbs, hIndNoQ, hTele1⟩ := hS1
  obtain ⟨hCMap, hCtNd, hCtAbs, hCtNoQ, hKF, hRF, hIdxNO, hFU, hCtWFB, hEnvNR, hHEq, hHIff, hHNE,
    hHFal⟩ := hS3
  have hLenC : vCtors.length = lkIt.ctors.length := by
    have h1 := congrArg List.length hCMap; simpa using h1
  obtain ⟨_, hReg⟩ := v2Ind_extract_wfbSem_and_regimes lps lkIt params indices resLvl vCtors
    true false false false false false false (v2Obs_okInd1 lps) hcl hfr hOkNE hLpsNd hResWf
    hIndAbs hRecAbs hCMap hCtNd hCtAbs hIndNoQ hCtNoQ (fun h => by cases h) (fun _ => rfl)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    ⟨hRF, hIdxNO, hFU,
      fun us hlen hok =>
        let ⟨hL, hP, hI⟩ := hTele1 us hlen hok; ⟨hL, hP, hI, hCtWFB us hlen hok⟩,
      hEnvNR⟩
    ⟨hHEq, hHIff, hHNE, hHFal⟩
  rcases hReg with ⟨hwfb, _⟩ | ⟨hLE, _⟩ | ⟨_, _, isKC, _, hwfbC, _⟩
  · have hCl' := VInductDecl.closed_addInduct hcl hwfb.wf
    have hLk := addInduct_const_lookup hwfb.wf
    have hWf := hCl'.1 _ _ (hLk.2.2 0 (by simp))
    simpa [VInductDecl.recUvars, vd, v2Obs_singleVd] using hWf
  · exact False.elim (Bool.false_ne_true hLE)
  · let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    have hClC := VInductDecl.closed_addInduct hcl hwfbC.wf
    have hLkC := addInduct_const_lookup hwfbC.wf
    have hWfC : (vdC.recTypeExpr 0 vIt).WF vdC.recUvars 0 := hClC.1 _ _ (hLkC.2.2 0 (by simp))
    have hUvC : vdC.recUvars = lps.length + 1 := by
      simp [VInductDecl.recUvars, vdC, vd, v2Obs_singleVd]
    rw [hUvC] at hWfC
    have hRecInst := v2Ind_recTypeExpr_instZero (vd := vdC) (d := 0) (vIt := vIt) rfl hwfbC.wf
      (by simp [vdC, vd, v2Obs_singleVd])
    have hRecSmall : ({ vdC with largeElim := false, isK := false }).recTypeExpr 0 vIt =
        vd.recTypeExpr 0 vIt := rfl
    rw [← hRecSmall, ← hRecInst]
    have hLsWf : ∀ l ∈ (.zero :: VLevel.params lps.length), l.WF lps.length := by
      intro l hl; rcases List.mem_cons.mp hl with rfl | htl
      · trivial
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp htl
        exact List.mem_range.mp hi
    exact ⟨wit_expr_instL_levelWF hLsWf hWfC.1, wit_expr_instL_closedN _ 0 hWfC.2⟩

/-! ## 2. Inductive, Quotient, and Batch Post-Inductive `.defnDecl`/`.thmDecl` Steppers -/

private theorem wit_step_ind_at {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {st : V2PiLpiSymTab} {used : List LkName} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2PiLpiLkEnvRel lkenv lkenvC)
    (hfr : EnvFreshAligned lkenvC env) (hle0 : Spec.VEnv.empty.LE env)
    (hqi0 : lkenv.quotInit = false)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRf0 : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hSt0 : v2PiLpiSymTabInv st budSub env lkenvC)
    (hQBud0 : v2PiLpiQuotBudInv lkenv budSub env)
    (hEq0 : hasEq = true → lkQuotCheckEqTypePure lkenv = true)
    (hUnused0 : ∀ nm, nm ∉ used → lkenv.find? nm = none)
    (hCont0 : ∀ d ∈ ds, LkEnvContainsDecl lkenvC d ∧ VEnvContainsDecl env d)
    (hIndD : v2PiLitIndDecl hasNat hasEqRefl st.2
      (.inductDecl lps params.length [lkIt] false) = true)
    (hLpsNd : lps.Nodup) (hCtNd : (lkIt.ctors.map LkConstructor.name).Nodup)
    (hIndNeRec : lkIt.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hFreshInd : lkIt.name ∉ used)
    (hFreshRec : vNameToLkName (lkNameToVName lkIt.name).mkRec ∉ used)
    (hFreshCt : ∀ c ∈ lkIt.ctors, c.name ∉ used ∧ c.name ≠ lkIt.name ∧
      c.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hNoRfDecl : v2MiqDeclDeclaresEqRefl (.inductDecl lps params.length [lkIt] false) = false ∨
      (hasEqRefl || v2MiqDeclDeclaresEqRefl (.inductDecl lps params.length [lkIt] false)) = true)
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
      hasEq = false → lkQuotCheckEqTypePure lkenv' = true) :
    let d := LkDecl.inductDecl lps params.length [lkIt] false
    let newNames := vNameToLkName (lkNameToVName lkIt.name).mkRec ::
      lkIt.name :: lkIt.ctors.map LkConstructor.name
    witOk (ds ++ [d]) (hasNat || v2MiqIsCanonNatDecl d)
      (hasEqRefl || v2MiqDeclDeclaresEqRefl d) (hasEq || v2MiqIsCanonEqDecl d) false
      (v2PiLpiUpdateFlagsInd st.1 d, v2PiLitIndEntries d ++ st.2) (newNames ++ used) := by
  intro d newNames
  have hIndAbs : lkenv.find? lkIt.name = none := hUnused0 _ hFreshInd
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none :=
    hUnused0 _ hFreshRec
  have hCtAbs : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none := fun c hc =>
    hUnused0 _ (hFreshCt c hc).1
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
  let recNm : LkName := vNameToLkName vIt.name.mkRec
  have hFrL : EnvFreshAligned lkenv env := v2PiLpiLkEnvRel_envFreshAligned hRel hfr
  have hRecWf := wit_recWf_of_s13 htr.wf_cast.closed hFrL hLpsNd hS1 hS3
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
    | none =>
      have hNone : ((recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
          lkenv.constants)).find? (fun p => p.1 == nm) = none := by
        rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hR)]
        exact wit_list_find_append_none (hCNone nm hNeC)
          (by rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hI)]; exact hf)
      rw [hNone] at hfd; cases hfd
    | some p =>
      have hSome : ((recNm, .recInfo rv) :: (cPairs ++ (lkIt.name, .inductInfo iv) ::
          lkenv.constants)).find? (fun p => p.1 == nm) = some p := by
        rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hR)]
        exact wit_list_find_append_some_r (hCNone nm hNeC)
          (by rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hI)]; exact hf)
      rw [hSome] at hfd
      exact Or.inr (Or.inr (Or.inr (by dsimp only [LkEnv.find?]; rw [hf]; exact hfd)))
  have hLeAddInd : env.LE (vd.addIndTypes env) := by
    refine ⟨fun nm ci hci => ?_, fun _ h => h⟩
    dsimp only [VInductDecl.addIndTypes, vd, v2Obs_singleVd, List.foldl, Spec.VEnv.addConstRaw]
    have hne : nm ≠ vIt.name := fun he => by
      have hNone := hFrL lkIt.name hIndAbs; rw [he, hNone] at hci; cases hci
    rw [ite_eq_right hne]; exact hci
  have hIndTr' : TrExprS (vd.addIndTypes env) lkenv lps .empty lkIt.type (vd.indTypeExpr vIt) :=
    trExprS_mono_env hLeAddInd (fun _ _ h => h) hIndTr
  have hIndTr6 : TrExprS (vd.addIndTypes env) lkenv' lps .empty lkIt.type (vd.indTypeExpr vIt) :=
    trExprS_mono_env (Spec.VEnv.le_refl _) hFindOld hIndTr'
  have hS2 : v2Stage2CheckOk lkIt indices resLvl true false false false false false false :=
    ⟨(fun h => by cases h), (fun _ => rfl), (fun h => by cases h), (fun h => by cases h),
     (fun h => by cases h), (fun h => by cases h)⟩
  have hS6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false false := by
    refine ⟨rfl, hFindOld, fun nm ci hfd => ?_, ⟨iv, hFindInd, hLpsNd, rfl, hIndTr6⟩,
      fun ciIdx lkC vC hlkC hvC => ?_, ⟨rv, hFindRec, (fun _ => ⟨rfl, rfl⟩), hLpsNd, ?_, ?_⟩⟩
    · rcases hFindNewOrOld nm ci hfd with ⟨rfl, rfl⟩ | ⟨ci0, lkC, hg, rfl, rfl⟩ | ⟨rfl, rfl⟩ | hold
      · exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨rfl, rv, rfl⟩)⟩
      · exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inl ⟨ci0, lkC, hg, rfl, _, rfl⟩)⟩
      · exact Or.inr ⟨0, lkIt, rfl, Or.inl ⟨rfl, iv, rfl⟩⟩
      · exact Or.inl hold
    · obtain ⟨hNm, hTrC⟩ := hCtorTr ciIdx lkC vC hlkC hvC
      exact ⟨hNm, _, hFindCtor ciIdx lkC hlkC, hLpsNd, rfl,
        trExprS_mono_env (Spec.VEnv.le_refl _) hFindOld hTrC⟩
    · simp [VInductDecl.recUvars, rv]
    · exact v2Miq_vExprToLkExpr_tr hLpsNd hRecWf fun _ hi => nomatch hi
  obtain ⟨budSub', bud', oc', lkenvC', env', hwf', htr', hRel', hFrC', hle', hLkI, hVI, hNat',
    hSt', hQBud'⟩ :=
    v2PiLpi_indStep_canonicalize htr hRel hfr hNat0 hSt0 hQBud0 hLpsNd hIndD hS1 hS2 hS3 hS6
      hIndTr' (fun i hi1 hi2 => (hCtorTr i _ _ (List.getElem?_eq_getElem hi1)
        (List.getElem?_eq_getElem hi2)).2) hNatTy
  have hUnused' : ∀ nm, nm ∉ newNames ++ used → lkenv'.find? nm = none := fun nm hnm => by
    rw [List.mem_append, not_or] at hnm
    have h1 := hnm.1; simp only [newNames, List.mem_cons, List.mem_map, not_or] at h1
    cases hf : lkenv'.find? nm with
    | none => rfl
    | some ci =>
      rcases hFindNewOrOld nm ci hf with ⟨rfl, _⟩ | ⟨_, lkC, hg, rfl, _⟩ | ⟨rfl, _⟩ | hold
      · exact False.elim (h1.1 rfl)
      · exact False.elim (h1.2.2 ⟨lkC, List.mem_of_getElem? hg, rfl⟩)
      · exact False.elim (h1.2.1 rfl)
      · rw [hUnused0 nm hnm.2] at hold; cases hold
  have hNoRf' : v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' := by
    intro hF
    rcases hNoRfDecl with hNoD | hOrT
    · simp only [Bool.or_eq_false_iff] at hF
      have hAbs0 := hNoRf0 hF.1
      have hDeclF : v2MiqDeclDeclaresEqRefl d = false := hNoD
      simp only [d, v2MiqDeclDeclaresEqRefl, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_false_iff, List.any_eq_false] at hDeclF
      cases hf : lkenv'.find? (lkStrName2 "Eq" "refl") with
      | none => rfl
      | some ci =>
        rcases hFindNewOrOld _ ci hf with ⟨hR, _⟩ | ⟨_, lkC, hg, hC, _⟩ | ⟨hI, _⟩ | hold
        · have hEq : LkName.str lkIt.name "rec".toUTF8.toList = lkStrName2 "Eq" "refl" := by
            rw [UnivV2IndObsBase.lkMkRecName_eq_vNameMkRec]; exact hR.symm
          rw [hEq] at hDeclF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true :=
            by t_kernel_rfl
          rw [ht] at hDeclF; cases hDeclF.1.2
        · have hC0 := hDeclF.2 lkC (List.mem_of_getElem? hg); rw [← hC] at hC0
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true :=
            by t_kernel_rfl
          exact False.elim (hC0 ht)
        · rw [← hI] at hDeclF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true :=
            by t_kernel_rfl
          rw [ht] at hDeclF; cases hDeclF.1.1
        · rw [hAbs0] at hold; cases hold
    · rw [hOrT] at hF; cases hF
  have hEq' : (hasEq || v2MiqIsCanonEqDecl d) = true → lkQuotCheckEqTypePure lkenv' = true := by
    intro hOr
    cases hE0 : hasEq with
    | false => exact hEqOut lkenv' hFindInd hFindCtor hOr hE0
    | true =>
      have hOld := hEq0 hE0
      unfold lkQuotCheckEqTypePure at hOld ⊢
      cases hfE : lkenv.find? (lkStrName1 "Eq") with
      | none => simp [hfE] at hOld
      | some ciE =>
        rw [hfE] at hOld; rw [hFindOld _ _ hfE]; cases ciE with
        | inductInfo iv0 =>
          dsimp only at hOld ⊢
          cases hlps : iv0.toConstantVal.levelParams with
          | nil => simp [hlps] at hOld
          | cons uE tl =>
          cases tl with | cons _ _ => simp [hlps] at hOld | nil =>
          cases hcs : iv0.ctors with | nil => simp [hlps, hcs] at hOld | cons rNm rtl =>
          cases rtl with | cons _ _ => simp [hlps, hcs] at hOld | nil =>
          simp only [hlps, hcs] at hOld ⊢
          split at hOld
          · rename_i hT; rw [ite_eq_left hT]
            cases hfR : lkenv.find? rNm with
            | none => simp [hfR] at hOld
            | some rci => rw [hfR] at hOld; rw [hFindOld _ _ hfR]; exact hOld
          · cases hOld
        | _ => simp at hOld
  refine ⟨budSub', bud', oc', lkenv', lkenvC', env', hwf', htr', hRel', hFrC',
    Spec.VEnv.le_trans hle0 hle', hqi0, hNat', hNoRf', hSt', hQBud', hEq', hUnused',
    fun d0 hd0 => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hd0
  rcases hd0 with hOld | rfl
  · obtain ⟨hCLo, hCVo⟩ := hCont0 d0 hOld
    exact ⟨lkEnvContainsDecl_mono_of_vEnv_le htr hle' hFrC' hCLo,
      vEnvContainsDecl_mono_le hle' hCVo⟩
  · exact ⟨hLkI, hVI⟩

private theorem wit_step_base {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {st : V2PiLpiSymTab} {used : List LkName} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType} (hW : witOk ds hasNat hasEqRefl hasEq false st used)
    (hInd : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true)
    (hLpsNd : lps.Nodup) (hCtNd : (lkIt.ctors.map LkConstructor.name).Nodup)
    (hIndNeRec : lkIt.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hFreshInd : lkIt.name ∉ used)
    (hFreshRec : vNameToLkName (lkNameToVName lkIt.name).mkRec ∉ used)
    (hFreshCt : ∀ c ∈ lkIt.ctors, c.name ∉ used ∧ c.name ≠ lkIt.name ∧
      c.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hNoEq : v2MiqIsCanonEqDecl (.inductDecl lps np [lkIt] false) = false)
    (hNoNat : v2MiqIsCanonNatDecl (.inductDecl lps np [lkIt] false) = false)
    (hNoBA : v2MiqIsCanonByteArrayDecl (.inductDecl lps np [lkIt] false) = false)
    (hNoRf : v2MiqDeclDeclaresEqRefl (.inductDecl lps np [lkIt] false) = false) :
    let d := LkDecl.inductDecl lps np [lkIt] false
    let newNames := vNameToLkName (lkNameToVName lkIt.name).mkRec ::
      lkIt.name :: lkIt.ctors.map LkConstructor.name
    witOk (ds ++ [d]) hasNat hasEqRefl hasEq false (st.1, v2PiLitIndEntries d ++ st.2)
      (newNames ++ used) := by
  obtain ⟨budSub, bud, oc, lkenv, lkenvC, env, _, htr, hRel, hfr, hle0, hqi0, hNat0, hNoRf0,
    hSt0, hQBud0, hEq0, hUnused0, hCont0⟩ := hW
  have hFrL := v2PiLpiLkEnvRel_envFreshAligned hRel hfr
  have hIndAbs : lkenv.find? lkIt.name = none := hUnused0 _ hFreshInd
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none :=
    hUnused0 _ hFreshRec
  have hCtAbs : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none := fun c hc =>
    hUnused0 _ (hFreshCt c hc).1
  obtain ⟨params, indices, resLvl, vCtors, hParLen, _, _, hIndTr, hS1, _, _, hCtorTr, hS3Of⟩ :=
    v2All5ZeroHyp_indDecl_specs (budSub := budSub) (env := env) (lkenv := lkenv)
      hInd hLpsNd hIndAbs hRecAbs hFrL htr.wf_cast.closed
  subst hParLen
  have hCtVNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup := by
    have hinj : Function.Injective lkNameToVName := fun a b h => by
      have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1
    have hmp : lkIt.ctors.map (fun c => lkNameToVName c.name) =
        (lkIt.ctors.map LkConstructor.name).map lkNameToVName := by rw [List.map_map]; rfl
    rw [hmp]; exact wit_nodup_map hinj hCtNd
  have hCtAbsV : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec := fun c hc =>
    ⟨hCtAbs c hc, fun h => (hFreshCt c hc).2.1 (lkNameToVName_inj h),
      fun h => (hFreshCt c hc).2.2 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1)⟩
  have hS3 := hS3Of true false false hCtVNd hCtAbsV (fun h => by cases h)
  have hIndD : v2PiLitIndDecl hasNat hasEqRefl st.2
      (.inductDecl lps params.length [lkIt] false) = true := by
    simp [v2PiLitIndDecl, v2MiqIndDecl, hInd]
  have hStep := wit_step_ind_at htr hRel hfr hle0 hqi0 hNat0 hNoRf0 hSt0 hQBud0 hEq0 hUnused0
    hCont0 hIndD hLpsNd hCtNd hIndNeRec hFreshInd hFreshRec hFreshCt (Or.inl hNoRf)
    (fun h => by rw [hNoNat] at h; cases h) hIndTr hS1 hCtorTr hS3
    (fun _ _ _ hOr hF => by rw [hF, hNoEq] at hOr; cases hOr)
  simpa [v2PiLpiUpdateFlagsInd, hNoNat, hNoRf, hNoEq, hNoBA] using hStep

private theorem wit_step_extra {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {st : V2PiLpiSymTab} {used : List LkName} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType} (hW : witOk ds hasNat hasEqRefl hasEq false st used)
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true)
    (hLpsNd : lps.Nodup) (hCtNd : (lkIt.ctors.map LkConstructor.name).Nodup)
    (hIndNeRec : lkIt.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hFreshInd : lkIt.name ∉ used)
    (hFreshRec : vNameToLkName (lkNameToVName lkIt.name).mkRec ∉ used)
    (hFreshCt : ∀ c ∈ lkIt.ctors, c.name ∉ used ∧ c.name ≠ lkIt.name ∧
      c.name ≠ vNameToLkName (lkNameToVName lkIt.name).mkRec)
    (hNoRfDecl : v2MiqDeclDeclaresEqRefl (.inductDecl lps np [lkIt] false) = false ∨
      (hasEqRefl || v2MiqDeclDeclaresEqRefl (.inductDecl lps np [lkIt] false)) = true)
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
      hasEq = false → lkQuotCheckEqTypePure lkenv' = true) :
    let d := LkDecl.inductDecl lps np [lkIt] false
    let newNames := vNameToLkName (lkNameToVName lkIt.name).mkRec ::
      lkIt.name :: lkIt.ctors.map LkConstructor.name
    witOk (ds ++ [d]) (hasNat || v2MiqIsCanonNatDecl d)
      (hasEqRefl || v2MiqDeclDeclaresEqRefl d) (hasEq || v2MiqIsCanonEqDecl d) false
      (v2PiLpiUpdateFlagsInd st.1 d, v2PiLitIndEntries d ++ st.2) (newNames ++ used) := by
  obtain ⟨budSub, bud, oc, lkenv, lkenvC, env, _, htr, hRel, hfr, hle0, hqi0, hNat0, hNoRf0,
    hSt0, hQBud0, hEq0, hUnused0, hCont0⟩ := hW
  have hFrL := v2PiLpiLkEnvRel_envFreshAligned hRel hfr
  have hIndAbs : lkenv.find? lkIt.name = none := hUnused0 _ hFreshInd
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none :=
    hUnused0 _ hFreshRec
  have hCtAbs : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none := fun c hc =>
    hUnused0 _ (hFreshCt c hc).1
  obtain ⟨params, indices, resLvl, vCtors, hParLen, hNatTy, _, _, hIndTr, hS1, _, _, hCtorTr,
    hS3Of⟩ := v2Miq_extraIndDecl_specs (budSub := budSub) (env := env) (lkenv := lkenv)
      hInd hIndAbs hRecAbs hFrL htr.wf_cast.closed hNat0 hNoRf0
  subst hParLen
  have hCtVNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup := by
    have hinj : Function.Injective lkNameToVName := fun a b h => by
      have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1
    have hmp : lkIt.ctors.map (fun c => lkNameToVName c.name) =
        (lkIt.ctors.map LkConstructor.name).map lkNameToVName := by rw [List.map_map]; rfl
    rw [hmp]; exact wit_nodup_map hinj hCtNd
  have hCtAbsV : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec := fun c hc =>
    ⟨hCtAbs c hc, fun h => (hFreshCt c hc).2.1 (lkNameToVName_inj h),
      fun h => (hFreshCt c hc).2.2 (by
        have h1 := congrArg vNameToLkName h; simpa [vNameToLkName_lkNameToVName] using h1)⟩
  have hS3 := hS3Of true false false hCtVNd hCtAbsV (fun h => by cases h)
  have hIndD : v2PiLitIndDecl hasNat hasEqRefl st.2
      (.inductDecl lps params.length [lkIt] false) = true := by
    simp [v2PiLitIndDecl, v2MiqIndDecl, hInd]
  exact wit_step_ind_at htr hRel hfr hle0 hqi0 hNat0 hNoRf0 hSt0 hQBud0 hEq0 hUnused0 hCont0
    hIndD hLpsNd hCtNd hIndNeRec hFreshInd hFreshRec hFreshCt hNoRfDecl hNatTy hIndTr hS1 hCtorTr
    hS3 (fun lkenv' h1 h2 h3 h4 => hEqOut lkenv' indices.length h1 h2 h3 h4)

private theorem wit_step_quot {ds : List LkDecl} {hasNat hasEqRefl : Bool}
    {st : V2PiLpiSymTab} {used : List LkName}
    (hW : witOk ds hasNat hasEqRefl true false st used)
    (hNoQ : lkStrName1 "Quot" ∉ used) (hNoQMk : lkStrName2 "Quot" "mk" ∉ used)
    (hNoQLift : lkStrName2 "Quot" "lift" ∉ used) (hNoQInd : lkStrName2 "Quot" "ind" ∉ used) :
    witOk (ds ++ [.quotDecl]) hasNat hasEqRefl true true
      ((st.1.1, st.1.2.1, st.1.2.2.1, st.1.2.2.2 || st.1.2.1), st.2)
      ([lkStrName2 "Quot" "ind", lkStrName2 "Quot" "lift", lkStrName2 "Quot" "mk",
        lkStrName1 "Quot"] ++ used) := by
  obtain ⟨budSub, bud, oc, lkenv, lkenvC, env, _, htr, hRel, hfr, hle0, hqi0, hNat0, hNoRf0,
    hSt0, hQBud0, hEq0, hUnused0, hCont0⟩ := hW
  have hQChk := hEq0 rfl
  have hNc : ∀ nm, nm ∉ used → lkenv.contains nm = false := fun nm hnu => by
    simp [LkEnv.contains, hUnused0 nm hnu]
  let lkenv' : LkEnv :=
    { constants :=
        (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
        (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants
    , quotInit := true, trustLevel := lkenv.trustLevel }
  have hqOk : lkEnvAddQuotPure lkenv = .ok lkenv' := by
    unfold lkEnvAddQuotPure
    simp only [hqi0, Bool.false_eq_true, ↓reduceIte, hQChk, Bool.not_true,
      hNc _ hNoQ, hNc _ hNoQMk, hNc _ hNoQLift, hNc _ hNoQInd, Bool.or_self]; rfl
  obtain ⟨bS', b', oc', lkeC', e', hwf', htr', hRel', hFrC', hle', hCL', hCV', hNat', hSt',
    hQBud'⟩ := v2PiLpi_quotStep_canonicalize htr hRel hfr hNat0 hSt0 hQBud0 hqOk
  have hFindSplit : ∀ nm, lkenv'.find? nm =
      if lkStrName2 "Quot" "ind" == nm then some (.quotInfo lkQuotIndVal)
      else if lkStrName2 "Quot" "lift" == nm then some (.quotInfo lkQuotLiftVal)
      else if lkStrName2 "Quot" "mk" == nm then some (.quotInfo lkQuotMkVal)
      else if lkStrName1 "Quot" == nm then some (.quotInfo lkQuotVal)
      else lkenv.find? nm := by
    intro nm; unfold LkEnv.find?; simp only [lkenv', List.find?_cons]
    by_cases h1 : (lkStrName2 "Quot" "ind" == nm) = true; · simp [h1]
    simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (lkStrName2 "Quot" "lift" == nm) = true; · simp [h2]
    simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (lkStrName2 "Quot" "mk" == nm) = true; · simp [h3]
    simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : (lkStrName1 "Quot" == nm) = true <;> simp [h4]
  have hUnused' : ∀ nm, nm ∉ ([lkStrName2 "Quot" "ind", lkStrName2 "Quot" "lift",
      lkStrName2 "Quot" "mk", lkStrName1 "Quot"] ++ used) → lkenv'.find? nm = none := by
    intro nm hnm; rw [List.mem_append, not_or] at hnm
    have h1 := hnm.1; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    rw [hFindSplit nm,
      beq_eq_false_iff_ne.mpr (Ne.symm h1.1), beq_eq_false_iff_ne.mpr (Ne.symm h1.2.1),
      beq_eq_false_iff_ne.mpr (Ne.symm h1.2.2.1), beq_eq_false_iff_ne.mpr (Ne.symm h1.2.2.2)]
    exact hUnused0 nm hnm.2
  have hNoRf' : v2MiqNoEqReflInv hasEqRefl lkenv' := fun hF => by
    rw [hFindSplit (lkStrName2 "Eq" "refl"),
      beq_eq_false_iff_ne.mpr (wit_name_ne (by t_kernel_rfl)),
      beq_eq_false_iff_ne.mpr (wit_name_ne (by t_kernel_rfl)),
      beq_eq_false_iff_ne.mpr (wit_name_ne (by t_kernel_rfl)),
      beq_eq_false_iff_ne.mpr (wit_name_ne (by t_kernel_rfl))]
    exact hNoRf0 hF
  have hPresQ : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hf; rw [hFindSplit nm]
    have hne : ∀ s, s ∉ used → (s == nm) = false := fun s hs =>
      beq_eq_false_iff_ne.mpr fun hEq => by subst hEq; rw [hUnused0 s hs] at hf; cases hf
    simp [hne _ hNoQInd, hne _ hNoQLift, hne _ hNoQMk, hne _ hNoQ, hf]
  have hEq' : true = true → lkQuotCheckEqTypePure lkenv' = true := fun _ => by
    unfold lkQuotCheckEqTypePure at hQChk ⊢
    cases hfE : lkenv.find? (lkStrName1 "Eq") with
    | none => simp [hfE] at hQChk
    | some ciE =>
      rw [hfE] at hQChk; rw [hPresQ _ _ hfE]; cases ciE with
      | inductInfo iv0 =>
        dsimp only at hQChk ⊢
        cases hlps : iv0.toConstantVal.levelParams with
        | nil => simp [hlps] at hQChk
        | cons uE tl =>
        cases tl with | cons _ _ => simp [hlps] at hQChk | nil =>
        cases hcs : iv0.ctors with | nil => simp [hlps, hcs] at hQChk | cons rNm rtl =>
        cases rtl with | cons _ _ => simp [hlps, hcs] at hQChk | nil =>
        simp only [hlps, hcs] at hQChk ⊢
        split at hQChk
        · rename_i hT; rw [ite_eq_left hT]
          cases hfR : lkenv.find? rNm with
          | none => simp [hfR] at hQChk
          | some rci => rw [hfR] at hQChk; rw [hPresQ _ _ hfR]; exact hQChk
        · cases hQChk
      | _ => simp at hQChk
  refine ⟨bS', b', oc', lkenv', lkeC', e', hwf', htr', hRel', hFrC',
    Spec.VEnv.le_trans hle0 hle', rfl, hNat', hNoRf', hSt', hQBud', hEq', hUnused',
    fun d0 hd0 => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hd0
  rcases hd0 with hOld | rfl
  · obtain ⟨hCLo, hCVo⟩ := hCont0 d0 hOld
    exact ⟨lkEnvContainsDecl_mono_of_vEnv_le htr hle' hFrC' hCLo,
      vEnvContainsDecl_mono_le hle' hCVo⟩
  · exact ⟨hCL', hCV'⟩

private theorem wit_step_defThm {ds : List LkDecl} {hasNat hasEqRefl hasEq hasQuot : Bool}
    {st : V2PiLpiSymTab} {used : List LkName} {d : LkDecl} {nm : LkName}
    (hW : witOk ds hasNat hasEqRefl hasEq hasQuot st used)
    (hChk : v2PiLpiCheckDecl st d = true)
    (hNm : (∀ dv, d = .defnDecl dv → dv.toConstantVal.name = nm) ∧
           (∀ tv, d = .thmDecl tv → tv.toConstantVal.name = nm))
    (hFresh : nm ∉ used) (hNoRfD : v2MiqDeclDeclaresEqRefl d = false)
    (hNoHook : ∀ s ∈ [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName],
      lkNameToVName nm ≠ s) :
    witOk (ds ++ [d]) hasNat hasEqRefl hasEq hasQuot
      (st.1, v2PiLpiDeclEntries st d ++ st.2) (nm :: used) := by
  obtain ⟨budSub, bud, oc, lkenv, lkenvC, env, _, htr, hRel, hfr, hle0, hqi0, hNat0, hNoRf0,
    hSt0, hQBud0, hEq0, hUnused0, hCont0⟩ := hW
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
    | _ => simp [v2PiLpiCheckDecl, v2PiLitCheckDecl] at hChk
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
    hSt', hQBud'⟩ :=
    v2PiLpi_defThmStep_canonicalize htr hRel hfr hNat0 hNoRf0 hSt0 hQBud0 hChk hCi hHooks hAdd
  have hUnused' : ∀ x, x ∉ nm :: used → lkenv'.find? x = none := fun x hx => by
    rw [List.mem_cons, not_or] at hx
    dsimp only [lkenv', LkEnv.find?]; rw [List.find?_cons, hCiNm,
      beq_eq_false_iff_ne.mpr (Ne.symm hx.1)]; exact hUnused0 x hx.2
  have hPres : ∀ x c0, lkenv.find? x = some c0 → lkenv'.find? x = some c0 := fun x c0 hf => by
    have hne : ci.name ≠ x := fun h => by rw [← h, hCiNm, hAbs] at hf; cases hf
    dsimp only [lkenv', LkEnv.find?]; rw [List.find?_cons, beq_eq_false_iff_ne.mpr hne]; exact hf
  have hEq' : hasEq = true → lkQuotCheckEqTypePure lkenv' = true := fun hE => by
    have hOld := hEq0 hE
    unfold lkQuotCheckEqTypePure at hOld ⊢
    cases hfE : lkenv.find? (lkStrName1 "Eq") with
    | none => simp [hfE] at hOld
    | some ciE =>
      rw [hfE] at hOld; rw [hPres _ _ hfE]; cases ciE with
      | inductInfo iv0 =>
        dsimp only at hOld ⊢
        cases hlps : iv0.toConstantVal.levelParams with
        | nil => simp [hlps] at hOld
        | cons uE tl =>
        cases tl with | cons _ _ => simp [hlps] at hOld | nil =>
        cases hcs : iv0.ctors with | nil => simp [hlps, hcs] at hOld | cons rNm rtl =>
        cases rtl with | cons _ _ => simp [hlps, hcs] at hOld | nil =>
        simp only [hlps, hcs] at hOld ⊢
        split at hOld
        · rename_i hT; rw [ite_eq_left hT]
          cases hfR : lkenv.find? rNm with
          | none => simp [hfR] at hOld
          | some rci => rw [hfR] at hOld; rw [hPres _ _ hfR]; exact hOld
        · cases hOld
      | _ => simp at hOld
  have hNoRf'' : v2MiqNoEqReflInv hasEqRefl lkenv' := by rwa [hNoRfD, Bool.or_false] at hNoRf'
  refine ⟨budSub', bud', oc, lkenv', lkenvC', env', hwf', htr', hRel', hfr',
    Spec.VEnv.le_trans hle0 hle', hqi0, hNat', hNoRf'', hSt', hQBud', hEq', hUnused',
    fun x hx => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hx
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

private def witDefThmListOk (st : V2PiLpiSymTab) (used : List LkName) : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .defnDecl dv =>
      let nm := dv.toConstantVal.name
      v2PiLpiCheckDecl st d && !used.any (v2All5ZeroHypNameEq nm) &&
      !v2MiqDeclDeclaresEqRefl d &&
      [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName].all
        (fun s => !v2All5ZeroHypVNameEq (lkNameToVName nm) s) &&
      witDefThmListOk (st.1, v2PiLpiDeclEntries st d ++ st.2) (nm :: used) rest
    | .thmDecl tv =>
      let nm := tv.toConstantVal.name
      v2PiLpiCheckDecl st d && !used.any (v2All5ZeroHypNameEq nm) &&
      !v2MiqDeclDeclaresEqRefl d &&
      [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName].all
        (fun s => !v2All5ZeroHypVNameEq (lkNameToVName nm) s) &&
      witDefThmListOk (st.1, v2PiLpiDeclEntries st d ++ st.2) (nm :: used) rest
    | _ => false

private theorem wit_step_defThm_list :
    ∀ (tail : List LkDecl) {ds : List LkDecl} {hasNat hasEqRefl hasEq hasQuot : Bool}
      {st : V2PiLpiSymTab} {used : List LkName},
      witOk ds hasNat hasEqRefl hasEq hasQuot st used →
      witDefThmListOk st used tail = true →
      SfStreamSoundDeclContainsCastB8 (ds ++ tail)
  | [], _, _, _, _, _, _, _, hW, _ => by rw [List.append_nil]; exact witOk_to_sound hW
  | d :: rest, ds, _, _, _, _, st, used, hW, hOk => by
    cases d with
    | defnDecl dv =>
      simp only [witDefThmListOk, Bool.and_eq_true, Bool.not_eq_true'] at hOk
      have h1 := wit_step_defThm (nm := dv.toConstantVal.name) hW hOk.1.1.1.1
        ⟨(fun _ h => by injection h with h; subst h; rfl), (fun _ h => by cases h)⟩
        (wit_not_mem hOk.1.1.1.2) hOk.1.1.2 (wit_noHook_of_check hOk.1.2)
      have h2 := wit_step_defThm_list rest h1 hOk.2
      simpa only [List.append_assoc, List.singleton_append] using h2
    | thmDecl tv =>
      simp only [witDefThmListOk, Bool.and_eq_true, Bool.not_eq_true'] at hOk
      have h1 := wit_step_defThm (nm := tv.toConstantVal.name) hW hOk.1.1.1.1
        ⟨(fun _ h => by cases h), (fun _ h => by injection h with h; subst h; rfl)⟩
        (wit_not_mem hOk.1.1.1.2) hOk.1.1.2 (wit_noHook_of_check hOk.1.2)
      have h2 := wit_step_defThm_list rest h1 hOk.2
      simpa only [List.append_assoc, List.singleton_append] using h2
    | _ => simp [witDefThmListOk] at hOk

/-! ## 3. Constructive 6-Decl Prelude + 14-Decl LPI Demo Soundness & 0-Hyp Witness -/

private theorem wit_eq_ty_eqv :
    (lkExpectedEqType (lkStrName1 "u")).eqv v2MiqEqIt.type = true := by
  simp [lkExpectedEqType, lkQuotRelTy, v2MiqEqIt, LkExpr.eqv, LkExpr.eqWith]

private theorem wit_eq_refl_ty_eqv :
    (LkExpr.forallE (lkStrName1 "α") (LkExpr.sort (LkLevel.param (lkStrName1 "u")))
      (LkExpr.forallE (lkStrName1 "a") (LkExpr.bvar 0)
        ((((LkExpr.const (lkStrName1 "Eq") [LkLevel.param (lkStrName1 "u")]).app
          (LkExpr.bvar 1)).app (LkExpr.bvar 0)).app (LkExpr.bvar 0))
        LkBinderInfo.default) LkBinderInfo.default).eqv
      (lkExpectedEqReflType (lkStrName1 "u")) = true := by
  simp [lkExpectedEqReflType, LkExpr.eqv, LkExpr.eqWith]

private theorem wit_eq_rec_eq :
    vNameToLkName (lkNameToVName (lkStrName1 "Eq")).mkRec = lkStrName2 "Eq" "rec" := rfl

private theorem wit_step_lpi_prelude6 :
    let d0 := v2All5ZeroHypFalseDecl
    let d1 := v2MiqNatDecl
    let d2 := v2MiqStringDecl
    let d3 := v2MiqByteArrayDecl
    let d4 := v2MiqEqDecl
    let tab5 := v2PiLitIndEntries d4 ++ v2PiLitIndEntries d3 ++ v2PiLitIndEntries d2 ++
      v2PiLitIndEntries d1 ++ v2PiLitIndEntries d0
    let used6 := [lkStrName2 "Quot" "ind", lkStrName2 "Quot" "lift", lkStrName2 "Quot" "mk",
      lkStrName1 "Quot", lkStrName2 "Eq" "rec", lkStrName1 "Eq", lkStrName2 "Eq" "refl",
      lkStrName2 "ByteArray" "rec", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk",
      lkStrName2 "String" "rec", lkStrName1 "String", lkStrName2 "String" "mk",
      lkStrName2 "Nat" "rec", lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ",
      lkStrName2 "False" "rec", lkStrName1 "False"]
    witOk [d0, d1, d2, d3, d4, .quotDecl] true true true true ((true, true, true, true), tab5)
      used6 := by
  have h0 := wit_step_base (lps := []) (np := 0) (lkIt := v2All5ZeroHypFalseIt) witOk_empty
    (by t_kernel_rfl) .nil .nil (wit_name_ne (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (fun _ h => by cases h)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  have h1 : witOk [v2All5ZeroHypFalseDecl, v2MiqNatDecl] true false false false
      ((true, false, false, false),
        v2PiLitIndEntries v2MiqNatDecl ++ v2PiLitIndEntries v2All5ZeroHypFalseDecl)
      [lkStrName2 "Nat" "rec", lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ",
       lkStrName2 "False" "rec", lkStrName1 "False"] := by
    have hEx : v2MiqExtraIndDecl false false (.inductDecl [] 0 [v2MiqNatIt] false) = true := by
      t_kernel_rfl
    have h := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqNatIt) h0 hEx .nil
      (by simp only [v2MiqNatIt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_false_eq_true, and_true, List.nodup_nil]
          exact wit_name_ne (by t_kernel_rfl))
      (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
      (wit_not_mem (by t_kernel_rfl))
      (fun c hc => by
        simp only [v2MiqNatIt, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
            wit_name_ne (by t_kernel_rfl)⟩)
      (Or.inl (by t_kernel_rfl))
      (fun _ _ _ _ hOr hF => by
        rw [hF, show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqNatIt] false) = false by
          t_kernel_rfl] at hOr; cases hOr)
    dsimp only [v2PiLpiUpdateFlagsInd] at h
    rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqNatIt] false) = true by t_kernel_rfl,
      show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
      show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
      show v2MiqIsCanonByteArrayDecl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl]
      at h
    simpa [v2All5ZeroHypFalseDecl, v2All5ZeroHypFalseIt, v2MiqNatDecl, v2MiqNatIt,
      show vNameToLkName (lkNameToVName (lkStrName1 "False")).mkRec = lkStrName2 "False" "rec" from
        rfl,
      show vNameToLkName (lkNameToVName (lkStrName1 "Nat")).mkRec = lkStrName2 "Nat" "rec" from
        rfl] using h
  have h2 : witOk [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl] true false false false
      ((true, false, false, false),
        v2PiLitIndEntries v2MiqStringDecl ++ v2PiLitIndEntries v2MiqNatDecl ++
          v2PiLitIndEntries v2All5ZeroHypFalseDecl)
      [lkStrName2 "String" "rec", lkStrName1 "String", lkStrName2 "String" "mk",
       lkStrName2 "Nat" "rec", lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ",
       lkStrName2 "False" "rec", lkStrName1 "False"] := by
    have hEx : v2MiqExtraIndDecl true false (.inductDecl [] 0 [v2MiqStringIt] false) = true := by
      t_kernel_rfl
    have h := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqStringIt) h1 hEx .nil
      (by simp [v2MiqStringIt]) (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
      (wit_not_mem (by t_kernel_rfl))
      (fun c hc => by
        simp only [v2MiqStringIt, List.mem_singleton] at hc; subst hc
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
      (Or.inl (by t_kernel_rfl))
      (fun _ _ _ _ hOr hF => by
        rw [hF, show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by
          t_kernel_rfl] at hOr; cases hOr)
    dsimp only [v2PiLpiUpdateFlagsInd] at h
    rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
      show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
      show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
      show v2MiqIsCanonByteArrayDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by
        t_kernel_rfl] at h
    simpa [List.append_assoc, v2MiqStringDecl, v2MiqStringIt,
      show vNameToLkName (lkNameToVName (lkStrName1 "String")).mkRec = lkStrName2 "String" "rec"
        from rfl] using h
  have h3 : witOk [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2MiqByteArrayDecl]
      true false false false
      ((true, false, true, false),
        v2PiLitIndEntries v2MiqByteArrayDecl ++ v2PiLitIndEntries v2MiqStringDecl ++
          v2PiLitIndEntries v2MiqNatDecl ++ v2PiLitIndEntries v2All5ZeroHypFalseDecl)
      [lkStrName2 "ByteArray" "rec", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk",
       lkStrName2 "String" "rec", lkStrName1 "String", lkStrName2 "String" "mk",
       lkStrName2 "Nat" "rec", lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ",
       lkStrName2 "False" "rec", lkStrName1 "False"] := by
    have hEx : v2MiqExtraIndDecl true false (.inductDecl [] 0 [v2MiqByteArrayIt] false) = true := by
      t_kernel_rfl
    have h := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqByteArrayIt) h2 hEx .nil
      (by simp [v2MiqByteArrayIt]) (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
      (wit_not_mem (by t_kernel_rfl))
      (fun c hc => by
        simp only [v2MiqByteArrayIt, List.mem_singleton] at hc; subst hc
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
      (Or.inl (by t_kernel_rfl))
      (fun _ _ _ _ hOr hF => by
        rw [hF, show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by
          t_kernel_rfl] at hOr; cases hOr)
    dsimp only [v2PiLpiUpdateFlagsInd] at h
    rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by
        t_kernel_rfl,
      show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by
        t_kernel_rfl,
      show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by t_kernel_rfl,
      show v2MiqIsCanonByteArrayDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = true by
        t_kernel_rfl] at h
    simpa [List.append_assoc, v2MiqByteArrayDecl, v2MiqByteArrayIt,
      show vNameToLkName (lkNameToVName (lkStrName1 "ByteArray")).mkRec =
        lkStrName2 "ByteArray" "rec" from rfl] using h
  have h4 : witOk [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2MiqByteArrayDecl,
      v2MiqEqDecl] true true true false
      ((true, true, true, false),
        v2PiLitIndEntries v2MiqEqDecl ++ v2PiLitIndEntries v2MiqByteArrayDecl ++
          v2PiLitIndEntries v2MiqStringDecl ++ v2PiLitIndEntries v2MiqNatDecl ++
          v2PiLitIndEntries v2All5ZeroHypFalseDecl)
      [lkStrName2 "Eq" "rec", lkStrName1 "Eq", lkStrName2 "Eq" "refl",
       lkStrName2 "ByteArray" "rec", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk",
       lkStrName2 "String" "rec", lkStrName1 "String", lkStrName2 "String" "mk",
       lkStrName2 "Nat" "rec", lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ",
       lkStrName2 "False" "rec", lkStrName1 "False"] := by
    have hEx : v2MiqExtraIndDecl true false (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) =
        true := by t_kernel_rfl
    have h := wit_step_extra (lps := [lkStrName1 "u"]) (np := 2) (lkIt := v2MiqEqIt) h3 hEx
      (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
      (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
      (wit_name_ne (by t_kernel_rfl))
      (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
      (fun c hc => by
        simp only [v2MiqEqIt, List.mem_singleton] at hc; subst hc
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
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
        unfold lkQuotCheckEqTypePure; rw [hIndEq]; dsimp only
        rw [wit_eq_ty_eqv, ite_eq_left rfl, hCt0]; exact wit_eq_refl_ty_eqv)
    dsimp only [v2PiLpiUpdateFlagsInd] at h
    rw [show v2MiqIsCanonNatDecl (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) = false by
        t_kernel_rfl,
      show v2MiqDeclDeclaresEqRefl (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) = true by
        t_kernel_rfl,
      show v2MiqIsCanonEqDecl (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) = true by
        t_kernel_rfl,
      show v2MiqIsCanonByteArrayDecl (.inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false) = false by
        t_kernel_rfl] at h
    simpa [List.append_assoc, wit_eq_rec_eq, v2MiqEqDecl, v2MiqEqIt] using h
  have h5 := wit_step_quot h4 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
  simpa using h5

public section

/-- **Constructive `SfBytesSoundDeclContainsCastB8` Witness for the 20-Decl All-6-Features LPI
Single `.lksf` File (`v2LpiFullDemoLksfBytes`):**
certifies full 19-rule `CastB` `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `VEnv.empty.LE`,
consistency, AND declaration containment across all 20 declarations (`[False, Nat, String,
ByteArray, Eq.{u}, .quotDecl]` + nested `.letE`/zeta, `.proj "ByteArray" 0` + projection iota,
`Nat.rec` + `natAdd 2 3 = 5`, `Eq.rec` + iota, `Quot.lift` reduction, `eta`, `proofIrrel`)! -/
theorem v2Lpi_fullDemo_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2LpiFullDemoLksfBytes := by
  refine ⟨v2LpiFullDemoDecls, v2LpiFullDemoLksfBytes_decode_eq, ?_⟩
  have hEq : v2LpiFullDemoDecls =
      [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2MiqByteArrayDecl,
        v2MiqEqDecl, .quotDecl] ++ v2LpiFullDemoDecls.drop 6 := by
    rw [← v2LpiFullDemoDecls_prefix]; exact (List.take_append_drop 6 v2LpiFullDemoDecls).symm
  rw [hEq]
  exact wit_step_defThm_list (v2LpiFullDemoDecls.drop 6) wit_step_lpi_prelude6 (by t_kernel_rfl)

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis Constructive Soundness Arch-Free Witness
(`v2PiLpi_archFree_sound_zero_hyp_witness`, `raw & whnf isForall = false`):**
bundles exact decoding, domain membership in
`lkSfV2SingleFileStd3NoMDataPostIndLpiDom (1024 * 1024) maxNativeArenaBytes`, AND constructive
`SfBytesSoundDeclContainsCastB8` for `v2LpiFullDemoLksfBytes` (all 6 MR-226 features in one
20-declaration single `.lksf` file)! -/
theorem v2PiLpi_archFree_sound_zero_hyp_witness :
    sfDecodeFilePure v2LpiFullDemoLksfBytes = some v2LpiFullDemoDecls ∧
    v2LpiFullDemoDecls.length = 20 ∧
    lkSfV2SingleFileStd3NoMDataPostIndLpiDom (1024 * 1024) maxNativeArenaBytes
      #[v2LpiFullDemoLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2LpiFullDemoLksfBytes :=
  ⟨v2LpiFullDemoLksfBytes_decode_eq, v2LpiFullDemoDecls_length,
   v2LpiFullDemoLksfBytes_in_dom (of_decide_eq_true (by t_kernel_rfl)) (by decide),
   v2Lpi_fullDemo_sound_constructive⟩

end

#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2PiLpi_archFree_sound_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2PiLpi_archFree_sound_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2PiLpi_archFree_sound_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2PostIndLpiWit OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2Lpi_fullDemo_sound_constructive
#assert_std3 v2PiLpi_archFree_sound_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiWit
