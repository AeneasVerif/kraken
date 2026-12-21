/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsCrMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Step Mode-V Kissat Prefix Chain & `#77`/`MR 96` `PrefixInv`
(`SingleFile/UnivKissat10ModeVStepsChain`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) concrete 10-step
`DeclAddOutcomeCastB7` prefix chain (`k = 0..10`) for `bs_kissat`:

1. **Exact 10-Decl Stream (`kissat10MkDecls`) & Honest Alignment / Obstructions:**
   - Decls `0, 1, 2, 4, 5` (`False`, `Nat`, `String`, `ByteArray`, `Eq`) are `rfl`-identical to
     `bs_kissat_decls`; decls `3, 7, 8, 9` match `lkenvKissat4`, `lkenvKissat8Mk`,
     `lkenvKissat9Mk`, `lkenvKissat10MkParam` verbatim.
   - Honest obstructions: `obstruct_raw_bs_kissat_strVal_noChar` (raw `.lit (.strVal _)` needs
     `Char` in `TrExprS`) and `obstruct_pure_cic_envKissat9ModeV_0_ne_20` (pure CIC on
     `envKissat9ModeV` cannot equate `0` with `20` without Mode-V native Kissat acceleration).
2. **Exact 10-Step Constructive `DeclAddOutcomeCastB7` Chain (`k = 0..9 → 10`):**
   - Decls `1..9` (`k = 0..8 → 9`): pure type theory building `envKissat9ModeV` (`ret = 0`) and
     Mode-V faithful `envKissat9` (`ret = 20`).
   - Decl `10` (`k = 9 → 10`, `thm kissat_unsat_ok`): Mode-V native Kissat acceleration via
     `bvSolve_kissatUnsat_evalNativeBinRc_20` (`evalNativeBinRc bvSolveVerifiedBin ... = 20#64`),
     closing `envKissat10` with `¬ False` and `HasTypeCastB ... vNameKissatUnsatOk`!
3. **Exact `#77 LoopCastB7` (`SfLoopStepSoundPrefixGuided`) & `MR 96` `PrefixInv`:**
   - `kissat10ModeVPrefixInv` (exact `#77` signature!), `kissat10ModeVPrefixInv_zero` (`hExtra0`),
     unconditional per-step `kissat10ModeVPrefixInv_step` (`k = 0..9`),
     `kissat10ModeVPrefixInv_ten_closed`, `kissat10ExactPrefixInv` (`GEnvModel`, `DefEqsSynInvB`,
     `CrMetaBaseWfB`, `DEnvModel`, `WFStd3CastB7`, `TrEnvCastB7`, `EnvFreshAligned`),
     `kissat10ExactPrefixInv_zero`, `kissat10ExactPrefixInv_ten_closed`, and projection
     `kissat10ExactPrefixInv_to_modeVPrefixInv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain

open scoped LeanQbe.T.FC LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsCrMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsChain leaked arch imports: {arch.toList}"

private theorem ite_root_ne_ch {α : Type _} {a b : VName} {ra rb : String} {x y : α}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : (if a = b then x else y) = y :=
  ite_eq_right (fun h => by
    subst h; rw [ha] at hb; injection hb with h1; exact hne (String.toUTF8_toList_inj h1))

private theorem isDefEqB_mono_ib_ch {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB IB1 bud env U v Γ e1 e2 T) : IsDefEqB IB2 bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hb => exact .sortDF h1 h2 heq (hIB _ hb)
  | constDF hc h1 h2 hw1 hw2 heq hok => exact .constDF hc h1 h2 hw1 hw2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hb _ _ ih1 ih2 => exact .lamDF (hIB _ hb) ih1 ih2
  | forallEDF hb1 hb2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hb1) (hIB _ hb2) ih1 ih2
  | defeq hb _ _ ih1 ih2 => exact .defeq (hIB _ hb) ih1 ih2
  | beta hb _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hb) ih1 ih2 ih3
  | eta hb _ _ ih1 ih2 => exact .eta (hIB _ hb) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

private theorem trExprS_thmTy_unique {env : Spec.VEnv} {lkenv : LkEnv} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty
      (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
        20).toConstantVal.type ty') :
    ty' = vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 := by
  dsimp only [lkKissatThmValK, lkAppsK, lkSymExprK, lkBAExprK, List.foldl] at h
  cases h with | app hf3 ha3 =>
  cases ha3 with | lit =>
  cases hf3 with | app hf2 ha2 =>
  cases hf2 with | app hf1 ha1 =>
  cases hf1 with | const hEq =>
  cases ha1 with | const hU =>
  cases ha2 with | app he5 ha5 =>
  cases ha5 with | const hWpC =>
  cases he5 with | app he4 ha4 =>
  cases ha4 with | lit =>
  cases he4 with | app he3 ha3b =>
  cases ha3b with | app hb1f hb1a =>
  cases hb1f with | const hBMk1 =>
  cases hb1a with | lit =>
  cases he3 with | app he2 ha2b =>
  cases ha2b with | app hb0f hb0a =>
  cases hb0f with | const hBMk0 =>
  cases hb0a with | lit =>
  cases he2 with | app he1 ha1b =>
  cases he1 with | const hEv =>
  cases ha1b with | app hsf hsa =>
  cases hsf with | const hSMk =>
  cases hsa with | lit =>
  simp only [lkLevelsToVLevels, lkLevelToVLevel, Option.map_some, Option.some.injEq] at hEq hU
  simp only [lkLevelsToVLevels, Option.some.injEq] at hWpC hBMk1 hBMk0 hEv hSMk
  subst hEq; subst hU; subst hWpC; subst hBMk1; subst hBMk0; subst hEv; subst hSMk
  rfl

private def nonRec1FieldDecl (nm cnm : VName) : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false,
    types := [{ name := nm, indices := [], ctors :=
      [{ name := cnm, fields := [.const vNameNat []], fieldSorts := [.succ .zero],
         indices := [] }] }] }

private theorem mk1_ne_mk1_ch {a b : String} (h : a ≠ b) : VName.mkStr1 a ≠ VName.mkStr1 b :=
  fun heq => by injection heq with _ h'; exact h (String.toUTF8_toList_inj h')

private theorem mk2_ne_mk2_fst_ch {a1 a2 b1 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 :=
  fun heq => by injection heq with h1 _; exact mk1_ne_mk1_ch h h1

local macro "kp_ch_ite" : tactic => `(tactic| (
  repeat first
    | rfl
    | rw [ite_eq_left rfl]
    | (split
       · rename_i hEqName
         exfalso
         revert hEqName
         first
           | exact mk1_ne_mk1_ch (by decide)
           | exact VName.mkStr1_ne_mkStr2 _ _ _
           | exact (VName.mkStr1_ne_mkStr2 _ _ _).symm
           | exact mk2_ne_mk2_fst_ch (by decide)
           | exact VName.mkStr2_ne_of_snd_ne (by decide))))

private theorem nonRec1Field_wf_and_wfb_ch {bud : VBudget} {env : Spec.VEnv}
    (tyNm ctorNm : VName) (rTy : String)
    (hTyR : vNameRoot tyNm = some rTy.toUTF8.toList)
    (hCtorR : vNameRoot ctorNm = some rTy.toUTF8.toList)
    (hRecR : vNameRoot tyNm.mkRec = some rTy.toUTF8.toList)
    (hneNat : rTy ≠ "Nat") (hneTC : tyNm ≠ ctorNm) (hneTR : tyNm ≠ tyNm.mkRec)
    (hneCR : ctorNm ≠ tyNm.mkRec)
    (hNatIn : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hOkNat : bud.okConst vNameNat [])
    (hFresh : ∀ nm, vNameRoot nm = some rTy.toUTF8.toList → env.constants nm = none) :
    (nonRec1FieldDecl tyNm ctorNm).WF env ∧
      InductWFB InBound7 bud env (nonRec1FieldDecl tyNm ctorNm) (fun _ => True) := by
  let decl := nonRec1FieldDecl tyNm ctorNm
  have hNS : vNameNat ≠ tyNm := fun h => by
    subst h
    have h1 : vNameRoot vNameNat = some "Nat".toUTF8.toList := rfl
    rw [h1] at hTyR; injection hTyR with h2; exact hneNat (String.toUTF8_toList_inj h2).symm
  have hSC : decl.SynthClosed := by
    apply VInductDecl.synthClosed_of_bool
    simp [decl, nonRec1FieldDecl, VInductDecl.synthClosedBool, VInductDecl.indTypeExpr,
      VInductDecl.ctorTypeExpr, VInductDecl.recTypeExpr, VInductDecl.allDefEqs,
      VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq,
      VInductDecl.mkRecCall, VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.isRec,
      VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, VInductDecl.kDefEq?,
      VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
      mkStructProjs, mkStructProj, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.ihBase, VExpr.hasConst, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
      VLevel.wfBool, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN,
      VExpr.instL, VExpr.instList, VLevel.params, VLevel.inst, hNS]
  have hWF : decl.WF env :=
    { nonempty := by simp [decl, nonRec1FieldDecl]
    , level_wf := trivial
    , names_nodup := by
        simp [decl, nonRec1FieldDecl, VInductDecl.allDeclaredNames, hneTC, hneTR, hneCR]
    , names_fresh := fun nm hnm => by
        simp only [decl, nonRec1FieldDecl, VInductDecl.allDeclaredNames, List.map_cons,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl
        · exact hFresh _ hTyR
        · exact hFresh _ hCtorR
        · exact hFresh _ hRecR
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [decl, nonRec1FieldDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by
        simp only [decl, nonRec1FieldDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
          fun _ h => False.elim (List.not_mem_nil h), .nil⟩
        · have hNIn :
              (decl.addIndTypes env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
            simp only [VInductDecl.addIndTypes, decl, nonRec1FieldDecl, List.foldl_cons,
              List.foldl_nil, Spec.VEnv.addConstRaw, hNS, ↓reduceIte]; exact hNatIn
          exact .constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        · left; simp [VInductDecl.hasIndOcc, VInductDecl.indNames, decl, nonRec1FieldDecl,
            VExpr.hasConst, hNS])
    , largeElim_iff := ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_succ 0), fun _ => rfl⟩
    , isK_iff := ⟨fun h => (by cases h), fun ⟨hz, _⟩ =>
        absurd (hz (fun _ => 0)) (by simp [decl, nonRec1FieldDecl, VLevel.eval])⟩
    , synth_closed := hSC }
  refine ⟨hWF, hWF, fun us hl _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
  refine ⟨by simp [nonRec1FieldDecl, VLevel.eval, InBound7], .nil,
    fun it hit => (by simp [nonRec1FieldDecl] at hit; subst hit; exact .nil),
    fun it hit c hc => ?_⟩
  simp only [nonRec1FieldDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
  refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by simp [VLevel.eval, InBound7])
      ?_ ?_ .nil, .nil⟩
  · have hNIn : (decl.addIndTypes env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
      simp only [VInductDecl.addIndTypes, decl, nonRec1FieldDecl, List.foldl_cons, List.foldl_nil,
        Spec.VEnv.addConstRaw, hNS, ↓reduceIte]; exact hNatIn
    have hOkN : (addIndTypesBudget bud decl (fun _ => True)).okConst vNameNat [] := by
      dsimp only [addIndTypesBudget, VInductDecl.indNames, decl, nonRec1FieldDecl]
      simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil,
        Bool.or_false, beq_eq_false_iff_ne.mpr hNS, Bool.false_eq_true, ↓reduceIte]
      exact hOkNat
    exact .constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN
  · left; simp [VInductDecl.hasIndOcc, VInductDecl.indNames, nonRec1FieldDecl,
      VExpr.hasConst, hNS]

public section

/-! ## 1. Exact 10-Decl Stream (`kissat10MkDecls`) & Honest Alignment / Obstructions -/

/-- Canonical 10-declaration `List LkDecl` matching `lkenvKissat1..lkenvKissat10MkParam` and
`envKissat1..envKissat10` (`String.mk (natLit kissatSymNat)` representation for `NativeBinWp`,
`bvSolveRc`, `kissat_unsat_ok`; `rfl`-identical to `bs_kissat_decls` on all 5 prelude inductives
`False`, `Nat`, `String`, `ByteArray`, `Eq`!). -/
@[expose] def kissat10MkDecls (stubRet claimRet : Nat) : List LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let uLv := LkLevel.param (lkStrName1 "u")
  let eEqU := LkExpr.const (lkStrName1 "Eq") [uLv]
  [ .inductDecl [] 0 [{ name := lkStrName1 "False", type := .sort .zero, ctors := [] }] false
  , .inductDecl [] 0
      [{ name := lkStrName1 "Nat", type := .sort (.succ .zero)
       , ctors :=
           [ { name := lkStrName2 "Nat" "zero", type := eNat }
           , { name := lkStrName2 "Nat" "succ"
             , type := .forallE (lkStrName1 "a") eNat eNat .default } ] }] false
  , .inductDecl [] 0
      [{ name := lkStrName1 "String", type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 "String" "mk"
            , type := .forallE (lkStrName1 "a") eNat eStr .default }] }] false
  , .defnDecl lkUInt64DefnValK
  , .inductDecl [] 0
      [{ name := lkStrName1 "ByteArray", type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 "ByteArray" "mk"
            , type := .forallE (lkStrName1 "a") eNat eBA .default }] }] false
  , .inductDecl [lkStrName1 "u"] 2
      [{ name := lkStrName1 "Eq"
       , type := .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
           (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
       , ctors :=
           [{ name := lkStrName2 "Eq" "refl"
            , type := .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
                (.app (.app (.app eEqU (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default }] }]
      false
  , .inductDecl [] 0
      [{ name := lkStrName1 "NativeBinWp"
       , type := lkWpIndValK.toConstantVal.type
       , ctors :=
           [{ name := lkStrName2 "NativeBinWp" "mk_bv_unsat"
            , type := (lkWpCtorValK kissatSymNat kissatUnsatProgNat
                kissatFuelNat kissatWorkCap).toConstantVal.type }] }] false
  , .defnDecl (lkEvalBinDefnValK stubRet)
  , .defnDecl (lkBvSolveDefnValK kissatSymNat)
  , .thmDecl (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
      claimRet) ]

theorem bs_kissat_decls_length : bs_kissat_decls.length = 10 := rfl

theorem kissat10MkDecls_length (stubRet claimRet : Nat) :
    (kissat10MkDecls stubRet claimRet).length = 10 := rfl

/-- Verbatim `rfl` identity between real `bs_kissat_decls` and `kissat10MkDecls 0 20` on ALL 5
prelude inductives (`False`, `Nat`, `String`, `ByteArray`, `Eq`). -/
theorem bs_kissat_decls_eq_mk_inducts :
    bs_kissat_decls[0]? = (kissat10MkDecls 0 20)[0]? ∧
    bs_kissat_decls[1]? = (kissat10MkDecls 0 20)[1]? ∧
    bs_kissat_decls[2]? = (kissat10MkDecls 0 20)[2]? ∧
    bs_kissat_decls[4]? = (kissat10MkDecls 0 20)[4]? ∧
    bs_kissat_decls[5]? = (kissat10MkDecls 0 20)[5]? :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Honest Obstruction 1 (`obstruct_raw_bs_kissat_strVal_noChar`):**
`envKissat10` has `envKissat10.constants vNameChar = none`, so by
`obstruct_trEnvCastB_raw_strLit_without_char`, any `lkenv` storing raw `.lit (.strVal bs)` in
`NativeBinWp.mk_bv_unsat` PROVABLY refutes `TrEnvCastB` without `Char`. -/
theorem obstruct_raw_bs_kissat_strVal_noChar {lkenv : LkEnv} {cv : LkConstructorVal}
    {bs : List UInt8} {eB0 eB1 eW : LkExpr}
    (hFind : lkenv.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo cv))
    (hTy : cv.toConstantVal.type =
      .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) (.lit (.strVal bs))) eB0) eB1)
        eW) :
    ¬ TrEnvCastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat10 lkenv := by
  have hNoChar : envKissat10.constants vNameChar = none := by
    have h10 : envKissat10 = kissatPrefixEnv 20 10 := rfl
    rw [h10]
    cases hc : (kissatPrefixEnv 20 10).constants vNameChar with
    | none => rfl
    | some ci =>
      exfalso
      rcases kissatPrefixEnv_const_cases (Nat.le_refl 10) hc with
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      all_goals
        have heq := h.2.1; revert heq
        first
          | exact VName.mkStr1_ne_of_ne (by decide)
          | exact VName.mkStr1_ne_mkStr2 _ _ _
  exact obstruct_trEnvCastB_raw_strLit_without_char boundedHierarchy8 hNoChar hFind hTy

/-- **Honest Obstruction 2 (`obstruct_pure_cic_envKissat9ModeV_0_ne_20`):**
In pure-CIC `envKissat9ModeV` (`stubRet = 0`), `trNatLit 0` and `trNatLit 20` are PROVABLY NOT
definitionally equal (`¬ IsDefEqCastB ... (trNatLit 0) (trNatLit 20) (.const vNameNat [])`),
proving that pure CIC without Mode-V native Kissat acceleration cannot discharge Decl #10
(`evalNativeBinRc ... = 20`)! -/
theorem obstruct_pure_cic_envKissat9ModeV_0_ne_20 :
    ¬ IsDefEqCastB InBound8 budKissat9ModeV envKissat9ModeV (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) [] (trNatLit 0) (trNatLit 20) (.const vNameNat []) := by
  intro hEq
  let H := boundedHierarchy8
  have hEq' : IsDefEqCastB InBound8 (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9)
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) [] (trNatLit 0) (trNatLit 20)
      (.const vNameNat []) := hEq
  have hM := gEnvModel_kissatPrefix 0 9 (by decide) 0 (fun _ => 1) (fun _ h => nomatch h)
  have hSyn := defEqsSynInvB_kissatPrefix 0 9 (by decide)
  have hcl := kissatPrefixEnv_closed 0 9
  have hT := isDefEqCastB_to_isDefEqTopB H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0
    (fun _ => 1) hcl (fun _ h => nomatch h) hM hSyn .nil hEq'
  have hEv : gEval H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1)
      (gKissatPrefixM H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) 0) []
      (trNatLit 0) =
      gEval H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1)
      (gKissatPrefixM H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) 0) []
      (trNatLit 20) := by
    have hGen : ∀ {e1 e2 T}, IsDefEqTopB InBound8 (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9)
        0 (fun _ => 1) [] e1 e2 T →
        gEval H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1)
          (gKissatPrefixM H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) 0) [] e1 =
        gEval H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1)
          (gKissatPrefixM H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) 0)
          [] e2 := by
      intro e1 e2 T hD
      induction hD with
      | ofB hB _ =>
        exact (gEval_sound_sem_isDefEqB H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0
          (fun _ => 1) hcl (fun _ h => nomatch h) hM hB .nil).1
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact hGen hT
  have hMZ : gKissatPrefixM H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) 0
      vNameNatZero [] = gNatZero H := by unfold gKissatPrefixM; kp_ch_ite
  have hMS : gKissatPrefixM H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) 0
      vNameNatSucc [] =
      gNatSuccVal H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) := by
    unfold gKissatPrefixM; kp_ch_ite
  have hB0 := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0
  obtain ⟨hN9, _, hS9, _, _, _⟩ :=
    kissatPrefix_ge2_lookups (ret := 0) (k := 9) (by decide) (by decide)
  have h0 := gEval_trNatLit H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) hcl
    hN9 hS9 (kissatPrefix_okC (by decide) hN9 hB0.hokN) (kissatPrefix_okC (by decide) hS9 hB0.hokS)
    hMZ hMS [] 0
  have h20 := gEval_trNatLit H (kissatPrefixBud 0 9) (kissatPrefixEnv 0 9) 0 (fun _ => 1) hcl
    hN9 hS9 (kissatPrefix_okC (by decide) hN9 hB0.hokN) (kissatPrefix_okC (by decide) hS9 hB0.hokS)
    hMZ hMS [] 20
  rw [h0, h20] at hEv
  have h020 : (0 : Nat) = 20 := (gNatElem_inj H hEv).1
  omega

/-! ## 2. Exact Constructive 10-Step `DeclAddOutcomeCastB7` Chain (`k = 0..9 → 10`) -/

private theorem kissat10_step_addDeclCastB7_0_to_6 :
    AddDeclCastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (kissatPrefixOc 0)
      (.induct vFalseDecl) budKissat1 budKissat1 envKissat1 ∧
    AddDeclCastB7 budKissat1 budKissat1 envKissat1 (kissatPrefixOc 1)
      (.induct vNatDecl) budKissat2 budKissat2 envKissat2 ∧
    AddDeclCastB7 budKissat2 budKissat2 envKissat2 (kissatPrefixOc 2)
      (.induct vStringDeclKw) budKissat3 budKissat3 envKissat3 ∧
    AddDeclCastB7 budKissat3 budKissat3 envKissat3 (kissatPrefixOc 3)
      (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
      budKissat4 budKissat4 envKissat4 ∧
    AddDeclCastB7 budKissat4 budKissat4 envKissat4 (kissatPrefixOc 4)
      (.induct vByteArrayDeclKw) budKissat5 budKissat5 envKissat5 ∧
    AddDeclCastB7 budKissat5 budKissat5 envKissat5 (kissatPrefixOc 5)
      (.induct vEqDecl) budKissat6 budKissat6 envKissat6 ∧
    AddDeclCastB7 budKissat6 budKissat6 envKissat6 (kissatPrefixOc 6)
      (.induct (vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap))
      budKissat7 budKissat7 envKissat7 := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0
  -- Step 0: False
  have hFalseWf : vFalseDecl.WF Spec.VEnv.empty :=
    { nonempty := vFalseDecl_wf.nonempty, level_wf := vFalseDecl_wf.level_wf
    , names_nodup := vFalseDecl_wf.names_nodup, names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vFalseDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by simp [vFalseDecl] at hit; subst hit; cases hc)
    , largeElim_iff := vFalseDecl_wf.largeElim_iff, isK_iff := vFalseDecl_wf.isK_iff
    , synth_closed := vFalseDecl_wf.synth_closed }
  have hA0 : AddDeclCastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (kissatPrefixOc 0)
      (.induct vFalseDecl) budKissat1 budKissat1 envKissat1 :=
    .induct (vFalseDecl_inductWFB_gen_w inBoundWf_le7 hFalseWf) respectsStdHooks_false_w
  -- Step 1: Nat
  have hNatWf : vNatDecl.WF envKissat1 :=
    { nonempty := vNatDecl_wf.nonempty, level_wf := vNatDecl_wf.level_wf
    , names_nodup := vNatDecl_wf.names_nodup
    , names_fresh := fun nm hnm => by
        have hr : vNameRoot nm = some "Nat".toUTF8.toList := by
          simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl | rfl <;> rfl
        rw [envKissat1_const_eq, ite_root_ne_ch hr rfl (by decide),
          ite_root_ne_ch hr rfl (by decide)]
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vNatDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => by
        simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨.nil, fun _ h => False.elim (List.not_mem_nil h), .nil⟩
        · refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
            fun _ h => False.elim (List.not_mem_nil h), .nil⟩
          · have hN1 : (vNatDecl.addIndTypes envKissat1).constants vNameNat =
                some ⟨0, .sort (.succ .zero)⟩ := by
              simp [VInductDecl.addIndTypes, VInductDecl.indTypeExpr, VExpr.foralls,
                vNatDecl, Spec.VEnv.addConstRaw]
            exact .constDF hN1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
          · right; simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
              VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
              VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
              VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]
    , largeElim_iff := vNatDecl_wf.largeElim_iff, isK_iff := vNatDecl_wf.isK_iff
    , synth_closed := vNatDecl_wf.synth_closed }
  have hA1 : AddDeclCastB7 budKissat1 budKissat1 envKissat1 (kissatPrefixOc 1)
      (.induct vNatDecl) budKissat2 budKissat2 envKissat2 :=
    .induct (vNatDecl_inductWFB_gen_w inBoundWf_le7 hNatWf) respectsStdHooks_nat_w
  -- Step 2: String
  have hNatIn2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (kissatPrefix_ge2_lookups (ret := 0) (k := 2) (Nat.le_refl 2) (by decide)).1
  have hOkNat2 : budKissat2.okConst vNameNat [] :=
    kissatPrefix_okC (ret := 0) (k := 2) (by decide) hNatIn2 hB.hokN
  have hStrPair := nonRec1Field_wf_and_wfb_ch vNameString vNameStringMk "String" rfl rfl rfl
    (by decide) (VName.mkStr1_ne_mkStr2 "String" "String" "mk")
    (VName.mkStr1_ne_mkStr2 "String" "String" "rec") (VName.mkStr2_ne_of_snd_ne (by decide))
    hNatIn2 hOkNat2 (fun nm hr => by
      rw [envKissat2_const_eq, ite_root_ne_ch hr rfl (by decide),
        ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide),
        ite_root_ne_ch hr rfl (by decide), envKissat1_const_eq,
        ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide)])
  have hStrHooks : RespectsStdHooks (.induct vStringDeclKw) :=
    respectsStdHooks_of_root_w (r := "String") (fun nm hnm => by
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA2 : AddDeclCastB7 budKissat2 budKissat2 envKissat2 (kissatPrefixOc 2)
      (.induct vStringDeclKw) budKissat3 budKissat3 envKissat3 :=
    .induct hStrPair.2 hStrHooks
  -- Step 3: UInt64
  have hNatIn3 : envKissat3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (kissatPrefix_ge2_lookups (ret := 0) (k := 3) (by decide) (by decide)).1
  have hOkNat3 : budKissat3.okConst vNameNat [] :=
    kissatPrefix_okC (ret := 0) (k := 3) (by decide) hNatIn3 hB.hokN
  have hUFr : envKissat3.constants vNameUInt64W = none := by
    rw [envKissat3_const_eq, ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      envKissat2_const_eq, ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      envKissat1_const_eq, ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameUInt64W = _) rfl (by decide)]
  have hUHooks : RespectsStdHooks
      (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat [])) :=
    respectsStdHooks_of_root_w (r := "UInt64") (fun nm hnm => by
      simp [declDeclaredNames] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA3 : AddDeclCastB7 budKissat3 budKissat3 envKissat3 (kissatPrefixOc 3)
      (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
      budKissat4 budKissat4 envKissat4 :=
    .defn hUFr hUHooks ⟨trivial, trivial⟩ ⟨(fun _ h => nomatch h), trivial⟩ rfl
      (by simp [VExpr.hasConst, hNatIn3]) rfl (fun _ _ h => h)
      (fun c us hc hok => by
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vUInt64DfW at hd
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vUInt64DfW at hd
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun _ _ _ => .constDF hNatIn3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hOkNat3)
      (fun _ _ _ => .constDF hNatIn3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hOkNat3)
  -- Step 4: ByteArray
  have hNatIn4 : envKissat4.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (kissatPrefix_ge2_lookups (ret := 0) (k := 4) (by decide) (by decide)).1
  have hOkNat4 : budKissat4.okConst vNameNat [] :=
    kissatPrefix_okC (ret := 0) (k := 4) (by decide) hNatIn4 hB.hokN
  have hBAPair := nonRec1Field_wf_and_wfb_ch vNameByteArray vNameByteArrayMk "ByteArray" rfl rfl rfl
    (by decide) (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk")
    (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec") (VName.mkStr2_ne_of_snd_ne (by decide))
    hNatIn4 hOkNat4 (fun nm hr => by
      rw [envKissat4_const_eq, ite_root_ne_ch hr rfl (by decide), envKissat3_const_eq,
        ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide),
        ite_root_ne_ch hr rfl (by decide), envKissat2_const_eq, ite_root_ne_ch hr rfl (by decide),
        ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide),
        ite_root_ne_ch hr rfl (by decide), envKissat1_const_eq, ite_root_ne_ch hr rfl (by decide),
        ite_root_ne_ch hr rfl (by decide)])
  have hBAHooks : RespectsStdHooks (.induct vByteArrayDeclKw) :=
    respectsStdHooks_of_root_w (r := "ByteArray") (fun nm hnm => by
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA4 : AddDeclCastB7 budKissat4 budKissat4 envKissat4 (kissatPrefixOc 4)
      (.induct vByteArrayDeclKw) budKissat5 budKissat5 envKissat5 :=
    .induct hBAPair.2 hBAHooks
  -- Step 5: Eq
  have hEqWf : vEqDecl.WF envKissat5 :=
    { nonempty := vEqDecl_wf.nonempty, level_wf := vEqDecl_wf.level_wf
    , names_nodup := vEqDecl_wf.names_nodup
    , names_fresh := fun nm hnm => by
        have hr : vNameRoot nm = some "Eq".toUTF8.toList := by
          simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl <;> rfl
        rw [envKissat5_const_eq, ite_root_ne_ch hr rfl (by decide),
          ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide),
          envKissat4_const_eq, ite_root_ne_ch hr rfl (by decide), envKissat3_const_eq,
          ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide),
          ite_root_ne_ch hr rfl (by decide), envKissat2_const_eq,
          ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide),
          ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide),
          envKissat1_const_eq, ite_root_ne_ch hr rfl (by decide), ite_root_ne_ch hr rfl (by decide)]
    , params_wf :=
        vEqDecl_wf.params_wf.mono_env (kissatPrefixEnv_le_of_le 0 (Nat.zero_le 5) (by decide))
    , indices_wf := fun it hit =>
        (vEqDecl_wf.indices_wf it hit).mono_env
          (kissatPrefixEnv_le_of_le 0 (Nat.zero_le 5) (by decide))
    , ctors_wf := fun it hit c hc => by
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ⟨.nil, fun idx hidx => (by simp at hidx; subst hidx; rfl),
          .cons (.bvar .zero) .nil⟩
    , largeElim_iff := vEqDecl_wf.largeElim_iff, isK_iff := vEqDecl_wf.isK_iff
    , synth_closed := vEqDecl_wf.synth_closed }
  have hA5 : AddDeclCastB7 budKissat5 budKissat5 envKissat5 (kissatPrefixOc 5)
      (.induct vEqDecl) budKissat6 budKissat6 envKissat6 :=
    .induct (vEqDecl_inductWFB_gen_w inBoundWf_le7 hEqWf (fun u hu => by
      have := hu u List.mem_cons_self; show u + 1 ≤ 7; omega)) respectsStdHooks_eq_w
  -- Step 6: NativeBinWp
  have hWpHooks : RespectsStdHooks
      (.induct (vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)) :=
    vNativeBinWpDecl_respectsStdHooks (vSymExpr kissatSymNat) (vBAExpr kissatUnsatProgNat)
      (vBAExpr kissatFuelNat) (trNatLit kissatWorkCap)
  have hA6 : AddDeclCastB7 budKissat6 budKissat6 envKissat6 (kissatPrefixOc 6)
      (.induct (vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap))
      budKissat7 budKissat7 envKissat7 :=
    .induct (vWpDeclParam_inductWFB kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
      hWpHooks
  exact ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩

private theorem kissat10_step_addDeclCastB7_7_to_9 (ret : Nat) :
    AddDeclCastB7 budKissat7 budKissat7 envKissat7 ocKissat10
      (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal ret))
      (kissatPrefixBud ret 8) (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ∧
    AddDeclCastB7 (kissatPrefixBud ret 8) (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10
      (.defn vNameBvSolveRc 0 (vBvSolveTy kissatSymNat) (vBvSolveVal kissatSymNat))
      (kissatPrefixBud ret 9) (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) ∧
    AddDeclCastB7 (kissatPrefixBud ret 9) (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) ocKissat10
      (.thm vNameKissatUnsatOk 0
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) (vThmVal ret))
      (kissatPrefixBud ret 10) (kissatPrefixBud ret 10) (kissatPrefixEnv ret 10) := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hWp7 := kissatPrefix_ge7_wp (ret := ret) (k := 7) (Nat.le_refl 7) (by decide)
  have hEv7Fr : envKissat7.constants vNameEvalNativeBinRc = none := by
    rw [envKissat7, envKissat7Param_const_eq,
      ite_root_ne_ch (rfl : vNameRoot vNameEvalNativeBinRc = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameEvalNativeBinRc = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameEvalNativeBinRc = _) rfl (by decide)]
    exact envKissat6_fresh_of_root (r := "evalNativeBinRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEvHooks : RespectsStdHooks (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal ret)) :=
    respectsStdHooks_of_root_w (r := "evalNativeBinRc") (fun nm hnm => by
      simp [declDeclaredNames] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEvTyWF : vEvalBinTy.WF 0 0 := VExpr.wf_of_wfBool (by
    simp [vEvalBinTy, VExpr.apps, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool])
  have hEvValWF : (vEvalBinVal ret).WF 0 0 := VExpr.wf_of_wfBool (by
    simp [vEvalBinVal, VExpr.apps, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
      trNatLit_levelWFBool, trNatLit_closedNBool])
  have hNatU7 : ∀ n, (trNatLit n).hasConst
      (fun nm => ((kissatPrefixEnv ret 7).constants nm).isNone) = false :=
    trNatLit_hasConst (by simp [hWp7.hcZ]) (by simp [hWp7.hStr.hcS])
  have hEvTyU : vEvalBinTy.hasConst (fun nm => (envKissat7.constants nm).isNone) = false := by
    change vEvalBinTy.hasConst (fun nm => ((kissatPrefixEnv ret 7).constants nm).isNone) = false
    simp [vEvalBinTy, VExpr.apps, VExpr.hasConst, hWp7.hStr.hcT, hWp7.hBA.hcT, hWp7.hcU, hWp7.hcWp]
  have hEvValU :
      (vEvalBinVal ret).hasConst (fun nm => (envKissat7.constants nm).isNone) = false := by
    change (vEvalBinVal ret).hasConst
      (fun nm => ((kissatPrefixEnv ret 7).constants nm).isNone) = false
    simp [vEvalBinVal, VExpr.apps, VExpr.hasConst, hWp7.hStr.hcT, hWp7.hBA.hcT, hWp7.hcU,
      hWp7.hcWp, hNatU7]
  have hEvTB7 : ∀ (v : Nat → Nat), HasTypeB InBound7 budKissat7 envKissat7 0 v []
      (vEvalBinVal ret) vEvalBinTy := fun v =>
    vEvalNativeBinRc_hasTypeB inBoundWf_le7 hWp7.hStr.hcT hWp7.hBA.hcT hWp7.hcU hWp7.hdU
      hWp7.hokDU hWp7.hcZ hWp7.hStr.hcS hWp7.hcWp hWp7.hStr.hokT hWp7.hBA.hokT hWp7.hokU
      hWp7.hokZ hWp7.hStr.hokS hWp7.hokWp ret
  have hA7 : AddDeclCastB7 budKissat7 budKissat7 envKissat7 ocKissat10
      (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal ret))
      (kissatPrefixBud ret 8) (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) :=
    .defn hEv7Fr hEvHooks hEvTyWF hEvValWF hEvTyU hEvValU rfl (fun _ _ h => h)
      (fun c us hc hok => by
        change (budAddDefn budKissat7 vNameEvalNativeBinRc (vEvalBinDf ret)
          (fun _ => True)).okConst c us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vEvalBinDf ret at hd
        change (budAddDefn budKissat7 vNameEvalNativeBinRc (vEvalBinDf ret)
          (fun _ => True)).okDefEq df us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vEvalBinDf ret at hd
        change (budAddDefn budKissat7 vNameEvalNativeBinRc (vEvalBinDf ret)
          (fun _ => True)).okDefEq df us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us _ _ => isDefEqB_to_isDefEqCastB
        (isDefEqB_mono_ib_ch (fun _ h => Nat.le_trans h (by decide)) (hEvTB7 _)))
      (fun us _ _ => hEvTB7 _)
  -- Step 8: bvSolveRc
  have hWp8 := kissatPrefix_ge7_wp (ret := ret) (k := 8) (by decide) (by decide)
  obtain ⟨hcEv8, _⟩ := kissatPrefix_ge8_evalBin (ret := ret) (k := 8) (Nat.le_refl 8) (by decide)
  have hBv8Fr : (kissatPrefixEnv ret 8).constants vNameBvSolveRc = none := by
    change (envKissat8Param _ _ _ _ ret).constants vNameBvSolveRc = none
    rw [envKissat8Param_const_eq,
      ite_root_ne_ch (rfl : vNameRoot vNameBvSolveRc = _) rfl (by decide),
      envKissat7Param_const_eq,
      ite_root_ne_ch (rfl : vNameRoot vNameBvSolveRc = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameBvSolveRc = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameBvSolveRc = _) rfl (by decide)]
    exact envKissat6_fresh_of_root (r := "bvSolveRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBvHooks : RespectsStdHooks
      (.defn vNameBvSolveRc 0 (vBvSolveTy kissatSymNat) (vBvSolveVal kissatSymNat)) :=
    respectsStdHooks_of_root_w (r := "bvSolveRc") (fun nm hnm => by
      simp [declDeclaredNames] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBvTyWF : (vBvSolveTy kissatSymNat).WF 0 0 := VExpr.wf_of_wfBool (by
    simp [vBvSolveTy, VExpr.apps, vSymExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
      trNatLit_levelWFBool, trNatLit_closedNBool])
  have hBvValWF : (vBvSolveVal kissatSymNat).WF 0 0 := VExpr.wf_of_wfBool (by
    simp [vBvSolveVal, VExpr.apps, vSymExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
      trNatLit_levelWFBool, trNatLit_closedNBool])
  have hNatU8 : ∀ n, (trNatLit n).hasConst
      (fun nm => ((kissatPrefixEnv ret 8).constants nm).isNone) = false :=
    trNatLit_hasConst (by simp [hWp8.hcZ]) (by simp [hWp8.hStr.hcS])
  have hBvTyU : (vBvSolveTy kissatSymNat).hasConst
      (fun nm => ((kissatPrefixEnv ret 8).constants nm).isNone) = false := by
    simp [vBvSolveTy, VExpr.apps, vSymExpr, VExpr.hasConst, hWp8.hBA.hcT, hWp8.hcU,
      hWp8.hcWp, hWp8.hStr.hcC, hNatU8]
  have hBvValU : (vBvSolveVal kissatSymNat).hasConst
      (fun nm => ((kissatPrefixEnv ret 8).constants nm).isNone) = false := by
    simp [vBvSolveVal, VExpr.apps, vSymExpr, VExpr.hasConst, hWp8.hBA.hcT, hWp8.hcU,
      hWp8.hcWp, hWp8.hStr.hcC, hcEv8, hNatU8]
  have hSym8 : ∀ v, HasTypeB InBound7 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) 0 v []
      (vSymExpr kissatSymNat) (.const vNameString []) := fun v => by
    have hC : HasTypeB InBound7 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) 0 v []
        (.const vNameStringMk []) (.forallE (.const vNameNat []) (.const vNameString [])) :=
      .constDF hWp8.hStr.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hWp8.hStr.hokC
    simpa [HasTypeB, vSymExpr, VExpr.inst] using IsDefEqB.appDF hC
      (trNatLit_hasTypeB hWp8.hcZ hWp8.hStr.hcS hWp8.hokZ hWp8.hStr.hokS kissatSymNat)
  have hBvTB8 : ∀ v, HasTypeB InBound7 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) 0 v []
      (vBvSolveVal kissatSymNat) (vBvSolveTy kissatSymNat) := fun v =>
    vBvSolveRc_hasTypeB inBoundWf_le7 (kissatPrefixEnv_closed ret 8) hWp8.hBA.hcT hWp8.hcU
      hWp8.hcWp hcEv8 hWp8.hBA.hokT hWp8.hokU hWp8.hokWp
      (kissatPrefix_okC (ret := ret) (k := 8) (by decide) hcEv8 hB.hokEv)
      (VExpr.wf_of_wfBool (by
        simp [vSymExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
          trNatLit_levelWFBool, trNatLit_closedNBool]))
      (hSym8 v)
  have hA8 : AddDeclCastB7 (kissatPrefixBud ret 8) (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8)
      ocKissat10 (.defn vNameBvSolveRc 0 (vBvSolveTy kissatSymNat) (vBvSolveVal kissatSymNat))
      (kissatPrefixBud ret 9) (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) :=
    .defn hBv8Fr hBvHooks hBvTyWF hBvValWF hBvTyU hBvValU rfl (fun _ _ h => h)
      (fun c us hc hok => by
        change (budAddDefn (kissatPrefixBud ret 8) vNameBvSolveRc (vBvSolveDf kissatSymNat)
          (fun _ => True)).okConst c us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vBvSolveDf kissatSymNat at hd
        change (budAddDefn (kissatPrefixBud ret 8) vNameBvSolveRc (vBvSolveDf kissatSymNat)
          (fun _ => True)).okDefEq df us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vBvSolveDf kissatSymNat at hd
        change (budAddDefn (kissatPrefixBud ret 8) vNameBvSolveRc (vBvSolveDf kissatSymNat)
          (fun _ => True)).okDefEq df us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us _ _ => isDefEqB_to_isDefEqCastB
        (isDefEqB_mono_ib_ch (fun _ h => Nat.le_trans h (by decide)) (hBvTB8 _)))
      (fun us _ _ => hBvTB8 _)
  -- Step 9: kissat_unsat_ok
  have hWp9 := kissatPrefix_ge7_wp (ret := ret) (k := 9) (by decide) (by decide)
  have hEq9 := kissatPrefix_ge6_eq (ret := ret) (k := 9) (by decide) (by decide)
  obtain ⟨_, hdEv9⟩ := kissatPrefix_ge8_evalBin (ret := ret) (k := 9) (by decide) (by decide)
  have hThmFr : (kissatPrefixEnv ret 9).constants vNameKissatUnsatOk = none := by
    change (envKissat9Param _ _ _ _ ret).constants vNameKissatUnsatOk = none
    rw [envKissat9Param_const_eq,
      ite_root_ne_ch (rfl : vNameRoot vNameKissatUnsatOk = _) rfl (by decide),
      envKissat8Param_const_eq,
      ite_root_ne_ch (rfl : vNameRoot vNameKissatUnsatOk = _) rfl (by decide),
      envKissat7Param_const_eq,
      ite_root_ne_ch (rfl : vNameRoot vNameKissatUnsatOk = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameKissatUnsatOk = _) rfl (by decide),
      ite_root_ne_ch (rfl : vNameRoot vNameKissatUnsatOk = _) rfl (by decide)]
    exact envKissat6_fresh_of_root (r := "kissat_unsat_ok") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hThmHooks : RespectsStdHooks (.thm vNameKissatUnsatOk 0
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) (vThmVal ret)) :=
    respectsStdHooks_of_root_w (r := "kissat_unsat_ok") (fun nm hnm => by
      simp [declDeclaredNames] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hThmTyWF : (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).WF 0 0 :=
    VExpr.wf_of_wfBool (by
      simp [vThmTy, VExpr.apps, vSymExpr, vBAExpr, VExpr.wfBool, VExpr.levelWFBool,
        VExpr.closedNBool, VLevel.wfBool, trNatLit_levelWFBool, trNatLit_closedNBool])
  have hThmValWF : (vThmVal ret).WF 0 0 := VExpr.wf_of_wfBool (by
    simp [vThmVal, VExpr.apps, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
      VLevel.wfBool, trNatLit_levelWFBool, trNatLit_closedNBool])
  have hNatU9 : ∀ n, (trNatLit n).hasConst
      (fun nm => ((kissatPrefixEnv ret 9).constants nm).isNone) = false :=
    trNatLit_hasConst (by simp [hWp9.hcZ]) (by simp [hWp9.hStr.hcS])
  have hThmTyU : (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).hasConst
      (fun nm => ((kissatPrefixEnv ret 9).constants nm).isNone) = false := by
    obtain ⟨hcEv9, _⟩ := kissatPrefix_ge8_evalBin (ret := ret) (k := 9) (by decide) (by decide)
    simp [vThmTy, VExpr.apps, vSymExpr, vBAExpr, VExpr.hasConst, hEq9.hcEq, hWp9.hcU, hcEv9,
      hWp9.hStr.hcC, hWp9.hBA.hcC, hWp9.hcCtor, hNatU9]
  have hThmValU : (vThmVal ret).hasConst
      (fun nm => ((kissatPrefixEnv ret 9).constants nm).isNone) = false := by
    simp [vThmVal, VExpr.apps, VExpr.hasConst, hEq9.hcRefl, hWp9.hcU, hNatU9]
  have hOkEqR1 : (kissatPrefixBud ret 9).okConst vNameEqRefl [1] :=
    kissatPrefix_okC (ret := ret) (k := 9) (by decide) hEq9.hcRefl (by
      change (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
        ret).okConst vNameEqRefl [1]
      have h6 := budKissat6_ok_lookups
      exact (kissatPrefixBud_okConst_iff_10 ret 6 (by decide)
        (by simp [(kissatPrefix_ge6_eq (ret := ret) (k := 6) (Nat.le_refl 6) (by decide)).hcRefl])
        ).mp h6.2.2.2.2.2.2.2.2.2.2.1)
  have hThmCast9 : ∀ (v : Nat → Nat),
      HasTypeCastB InBound8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) ocKissat10 0 v []
        (vThmVal ret) (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) :=
    fun v => by
      have hNat9 : ∀ n, HasTypeCastB InBound8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9)
          ocKissat10 0 v [] (trNatLit n) (.const vNameNat []) := fun n =>
        isDefEqB_to_isDefEqCastB (trNatLit_hasTypeB hWp9.hcZ hWp9.hStr.hcS hWp9.hokZ
          hWp9.hStr.hokS n)
      have hSym9 : HasTypeCastB InBound8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9)
          ocKissat10 0 v [] (vSymExpr kissatSymNat) (.const vNameString []) := by
        have hC : HasTypeCastB InBound8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9)
            ocKissat10 0 v [] (.const vNameStringMk [])
            (.forallE (.const vNameNat []) (.const vNameString [])) :=
          .constDF hWp9.hStr.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
            hWp9.hStr.hokC
        simpa [HasTypeCastB, vSymExpr, VExpr.inst] using IsDefEqCastB.appDF hC (hNat9 kissatSymNat)
      have hBA9 : ∀ n, HasTypeCastB InBound8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9)
          ocKissat10 0 v [] (vBAExpr n) (.const vNameByteArray []) := fun n => by
        have hC : HasTypeCastB InBound8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9)
            ocKissat10 0 v [] (.const vNameByteArrayMk [])
            (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
          .constDF hWp9.hBA.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
            hWp9.hBA.hokC
        simpa [HasTypeCastB, vBAExpr, VExpr.inst] using IsDefEqCastB.appDF hC (hNat9 n)
      have hWork9 : HasTypeCastB InBound8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9)
          ocKissat10 0 v [] (trNatLit kissatWorkCap) (.const vNameUInt64W []) :=
        .defeq (u := .succ .zero) (by show 1 ≤ 8; omega)
          (.symm (.extra (ls := []) hWp9.hdU rfl (fun _ h => nomatch h) hWp9.hokDU))
          (hNat9 kissatWorkCap)
      have hcur : ∀ {I0 np ni nf nrecs curIdx},
          ocKissat10 I0 np ni nf nrecs curIdx → curIdx < nf := fun h => by
        rcases h with h | h <;> (obtain ⟨_, _, _, _, _, _, _, hnf, _, hlt, _⟩ := h; exact hnf ▸ hlt)
      exact vKissatUnsatOk_hasTypeCastB inBoundWf_le8 (kissatPrefixEnv_closed ret 9) hcur
        hWp9.hStr.hcT hWp9.hBA.hcT hWp9.hcU hWp9.hdU hWp9.hokDU hWp9.hcZ hWp9.hStr.hcS
        hEq9.hcEq hEq9.hcRefl hWp9.hcWp hWp9.hcCtor hWp9.hStr.hokT hWp9.hBA.hokT hWp9.hokU
        hWp9.hokZ hWp9.hStr.hokS
        (kissatPrefix_okC (ret := ret) (k := 9) (by decide) hEq9.hcEq hB.hokEq1) hOkEqR1
        hWp9.hokWp hWp9.hokCtor hdEv9
        (kissatPrefix_okD (ret := ret) (k := 9) (by decide) hdEv9 hB.hokDEv)
        (VExpr.wf_of_wfBool (by
          simp [vSymExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
            trNatLit_levelWFBool, trNatLit_closedNBool]))
        (VExpr.wf_of_wfBool (by
          simp [vBAExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
            trNatLit_levelWFBool, trNatLit_closedNBool]))
        (VExpr.wf_of_wfBool (by
          simp [vBAExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
            trNatLit_levelWFBool, trNatLit_closedNBool]))
        (VExpr.wf_of_wfBool (by
          simp [VExpr.wfBool, trNatLit_levelWFBool, trNatLit_closedNBool]))
        hSym9 (hBA9 kissatUnsatProgNat) (hBA9 kissatFuelNat) hWork9
  have hA9 : AddDeclCastB7 (kissatPrefixBud ret 9) (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9)
      ocKissat10 (.thm vNameKissatUnsatOk 0
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) (vThmVal ret))
      (kissatPrefixBud ret 10) (kissatPrefixBud ret 10) (kissatPrefixEnv ret 10) :=
    .thm hThmFr hThmHooks hThmTyWF hThmValWF hThmTyU hThmValU rfl (fun _ _ h => h)
      (fun c us hc hok => by
        change (budAddConst (kissatPrefixBud ret 9) vNameKissatUnsatOk
          (fun _ => True)).okConst c us at hok
        dsimp only [budAddConst] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun _ _ h => h) (fun _ _ h => h) (fun us _ _ => hThmCast9 _)
  exact ⟨hA7, hA8, hA9⟩

/-- **Exact 10-Step `AddDeclCastB7` Chain Across ALL `k = 0..9` (`envKissat0 → envKissat10`):**
valid for BOTH `ret = 0` (steps `0..8` building `envKissat9ModeV`) AND `ret = 20` (all 10 steps
`0..9` building `envKissat10`). -/
theorem kissat10_step_addDeclCastB7 (ret : Nat) :
    AddDeclCastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (kissatPrefixOc 0)
      (.induct vFalseDecl) budKissat1 budKissat1 envKissat1 ∧
    AddDeclCastB7 budKissat1 budKissat1 envKissat1 (kissatPrefixOc 1)
      (.induct vNatDecl) budKissat2 budKissat2 envKissat2 ∧
    AddDeclCastB7 budKissat2 budKissat2 envKissat2 (kissatPrefixOc 2)
      (.induct vStringDeclKw) budKissat3 budKissat3 envKissat3 ∧
    AddDeclCastB7 budKissat3 budKissat3 envKissat3 (kissatPrefixOc 3)
      (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
      budKissat4 budKissat4 envKissat4 ∧
    AddDeclCastB7 budKissat4 budKissat4 envKissat4 (kissatPrefixOc 4)
      (.induct vByteArrayDeclKw) budKissat5 budKissat5 envKissat5 ∧
    AddDeclCastB7 budKissat5 budKissat5 envKissat5 (kissatPrefixOc 5)
      (.induct vEqDecl) budKissat6 budKissat6 envKissat6 ∧
    AddDeclCastB7 budKissat6 budKissat6 envKissat6 (kissatPrefixOc 6)
      (.induct (vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap))
      budKissat7 budKissat7 envKissat7 ∧
    AddDeclCastB7 budKissat7 budKissat7 envKissat7 ocKissat10
      (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal ret))
      (kissatPrefixBud ret 8) (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ∧
    AddDeclCastB7 (kissatPrefixBud ret 8) (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10
      (.defn vNameBvSolveRc 0 (vBvSolveTy kissatSymNat) (vBvSolveVal kissatSymNat))
      (kissatPrefixBud ret 9) (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) ∧
    AddDeclCastB7 (kissatPrefixBud ret 9) (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) ocKissat10
      (.thm vNameKissatUnsatOk 0
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) (vThmVal ret))
      (kissatPrefixBud ret 10) (kissatPrefixBud ret 10) (kissatPrefixEnv ret 10) :=
  let ⟨h0, h1, h2, h3, h4, h5, h6⟩ := kissat10_step_addDeclCastB7_0_to_6
  let ⟨h7, h8, h9⟩ := kissat10_step_addDeclCastB7_7_to_9 ret
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Constructive `DeclAddOutcomeCastB7` for ALL 4 non-inductive declarations (`UInt64` at `k = 3`,
`evalNativeBinRc` at `k = 7`, `bvSolveRc` at `k = 8`, and Mode-V accelerated `kissat_unsat_ok` at
`k = 9` driven by `bvSolve_kissatUnsat_evalNativeBinRc_20 = 20#64`!). -/
theorem kissat10_defn_thm_declAddOutcomeCastB7 (ret : Nat) :
    DeclAddOutcomeCastB7 budKissat3 budKissat3 lkenvKissat3 envKissat3 (kissatPrefixOc 3)
      (.defnDecl lkUInt64DefnValK)
      budKissat4 budKissat4 lkenvKissat4 envKissat4 (kissatPrefixOc 4) ∧
    DeclAddOutcomeCastB7 budKissat7 budKissat7 lkenvKissat7Mk envKissat7 ocKissat10
      (.defnDecl (lkEvalBinDefnValK ret))
      (kissatPrefixBud ret 8) (kissatPrefixBud ret 8)
      (lkenvKissat8Mk ret) (kissatPrefixEnv ret 8) ocKissat10 ∧
    DeclAddOutcomeCastB7 (kissatPrefixBud ret 8) (kissatPrefixBud ret 8)
      (lkenvKissat8Mk ret) (kissatPrefixEnv ret 8) ocKissat10
      (.defnDecl (lkBvSolveDefnValK kissatSymNat))
      (kissatPrefixBud ret 9) (kissatPrefixBud ret 9)
      (lkenvKissat9Mk ret) (kissatPrefixEnv ret 9) ocKissat10 ∧
    DeclAddOutcomeCastB7 (kissatPrefixBud ret 9) (kissatPrefixBud ret 9)
      (lkenvKissat9Mk ret) (kissatPrefixEnv ret 9) ocKissat10
      (.thmDecl (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret))
      (kissatPrefixBud ret 10) (kissatPrefixBud ret 10)
      (lkenvKissat10MkParam ret) (kissatPrefixEnv ret 10) ocKissat10 := by
  obtain ⟨_, _, _, hA3, _, _, _, hA7, hA8, hA9⟩ := kissat10_step_addDeclCastB7 ret
  have hAddC : ∀ {k : Nat} (hk : k ≤ 9) {ci : LkConstInfo},
      (kissatPrefixEnv ret k).constants (lkNameToVName ci.name) = none →
      (kissatPrefixLkEnv ret k).addConst ci =
        some { kissatPrefixLkEnv ret k with
               constants := (ci.name, ci) :: (kissatPrefixLkEnv ret k).constants } := by
    intro k hk ci hFr
    have hAl := envFreshAligned_kissatPrefix ret k (by omega)
    have hNone : (kissatPrefixLkEnv ret k).find? ci.name = none := by
      cases hf : (kissatPrefixLkEnv ret k).find? ci.name with
      | none => rfl
      | some ci0 =>
        exfalso
        have hTr := trEnvCastB7_kissatPrefix ret k (by omega)
        obtain ⟨vc, hvc, _⟩ := hTr.consts_tr ci.name ci0 hf
        rw [hFr] at hvc; cases hvc
    have hCont : (kissatPrefixLkEnv ret k).contains ci.name = false := by
      simp [LkEnv.contains, LkEnv.find?] at hNone ⊢
      exact hNone
    simp [LkEnv.addConst, hCont]
  -- Step 3: UInt64
  have hFr3 : envKissat3.constants vNameUInt64W = none := by
    cases hA3 with | defn hf _ _ _ _ _ _ _ _ _ _ _ _ => exact hf
  have hTr3 : TrExprS envKissat3 lkenvKissat3 [] .empty lkUInt64DefnValK.toConstantVal.type
      (.sort (.succ .zero)) ∧
      TrExprS envKissat3 lkenvKissat3 [] .empty lkUInt64DefnValK.value (.const vNameNat []) :=
    ⟨.sort rfl, .const rfl⟩
  -- Step 7: evalNativeBinRc
  have hFr7 : envKissat7.constants vNameEvalNativeBinRc = none := by
    cases hA7 with | defn hf _ _ _ _ _ _ _ _ _ _ _ _ => exact hf
  have hTr7 : TrExprS envKissat7 lkenvKissat7Mk [] .empty (lkEvalBinDefnValK ret).toConstantVal.type
      vEvalBinTy ∧
      TrExprS envKissat7 lkenvKissat7Mk [] .empty (lkEvalBinDefnValK ret).value (vEvalBinVal ret) :=
    ⟨.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
       (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
         (.bvar rfl)) (.const rfl))))),
     .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
       (.lam (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
         (.bvar rfl)) .lit))))⟩
  -- Step 8: bvSolveRc
  have hFr8 : (kissatPrefixEnv ret 8).constants vNameBvSolveRc = none := by
    cases hA8 with | defn hf _ _ _ _ _ _ _ _ _ _ _ _ => exact hf
  have hTrSym8 : ∀ Δ, TrExprS (kissatPrefixEnv ret 8) (lkenvKissat8Mk ret) [] Δ
      (lkSymExprK kissatSymNat) (vSymExpr kissatSymNat) := fun _ => .app (.const rfl) .lit
  have hTr8 : TrExprS (kissatPrefixEnv ret 8) (lkenvKissat8Mk ret) [] .empty
      (lkBvSolveDefnValK kissatSymNat).toConstantVal.type (vBvSolveTy kissatSymNat) ∧
      TrExprS (kissatPrefixEnv ret 8) (lkenvKissat8Mk ret) [] .empty
        (lkBvSolveDefnValK kissatSymNat).value (vBvSolveVal kissatSymNat) :=
    ⟨.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
       (.forallE (.app (.app (.app (.app (.const rfl) (hTrSym8 _)) (.bvar rfl)) (.bvar rfl))
         (.bvar rfl)) (.const rfl)))),
     .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
       (.lam (.app (.app (.app (.app (.const rfl) (hTrSym8 _)) (.bvar rfl)) (.bvar rfl))
         (.bvar rfl))
         (.app (.app (.app (.app (.app (.const rfl) (hTrSym8 _)) (.bvar rfl)) (.bvar rfl))
           (.bvar rfl)) (.bvar rfl)))))⟩
  -- Step 9: kissat_unsat_ok
  have hFr9 : (kissatPrefixEnv ret 9).constants vNameKissatUnsatOk = none := by
    cases hA9 with | thm hf _ _ _ _ _ _ _ _ _ _ _ => exact hf
  have hTr9 : TrExprS (kissatPrefixEnv ret 9) (lkenvKissat9Mk ret) [] .empty
      (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
        ret).toConstantVal.type
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) ∧
      TrExprS (kissatPrefixEnv ret 9) (lkenvKissat9Mk ret) [] .empty
        (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).value
        (vThmVal ret) :=
    ⟨.app (.app (.app (.const rfl) (.const rfl))
       (.app (.app (.app (.app (.app (.const rfl) (.app (.const rfl) .lit))
         (.app (.const rfl) .lit)) (.app (.const rfl) .lit)) .lit) (.const rfl))) .lit,
     .app (.app (.const rfl) (.const rfl)) .lit⟩
  refine ⟨⟨wfStd3CastB7_kissatPrefix ret 4, trEnvCastB7_kissatPrefix ret 4 (by decide),
      envFreshAligned_kissatPrefix ret 4 (by decide), kissatPrefixEnv_le_step ret 3 (by decide),
      rfl, rfl, List.nodup_nil, hAddC (k := 3) (by decide) hFr3,
      _, _, hTr3.1, hTr3.2, hA3⟩,
    ⟨wfStd3CastB7_kissatPrefix ret 8, trEnvCastB7_kissatPrefix ret 8 (by decide),
      envFreshAligned_kissatPrefix ret 8 (by decide), kissatPrefixEnv_le_step ret 7 (by decide),
      rfl, rfl, List.nodup_nil, hAddC (k := 7) (by decide) hFr7,
      _, _, hTr7.1, hTr7.2, hA7⟩,
    ⟨wfStd3CastB7_kissatPrefix ret 9, trEnvCastB7_kissatPrefix ret 9 (by decide),
      envFreshAligned_kissatPrefix ret 9 (by decide), kissatPrefixEnv_le_step ret 8 (by decide),
      rfl, rfl, List.nodup_nil, hAddC (k := 8) (by decide) hFr8,
      _, _, hTr8.1, hTr8.2, hA8⟩,
    ⟨wfStd3CastB7_kissatPrefix ret 10, trEnvCastB7_kissatPrefix ret 10 (by decide),
      envFreshAligned_kissatPrefix ret 10 (by decide), kissatPrefixEnv_le_step ret 9 (by decide),
      rfl, List.nodup_nil, hAddC (k := 9) (by decide) hFr9,
      _, _, hTr9.1, hTr9.2, hA9⟩⟩

/-- **Mode-V Native Kissat-Accelerated Step #10 (`k = 9 → 10`, `thm kissat_unsat_ok`)**:
instantiates Step #10's `DeclAddOutcomeCastB7` at the EXACT native return value
`rc = (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn kissatUnsatBA kissatFuelBA
8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton).toNat` (`= 20` via
`bvSolve_kissatUnsat_evalNativeBinRc_20`!), closing `envKissat10` with BOTH `¬ False` and
`HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) []
(.const vNameKissatUnsatOk []) (vThmTy ... 20)`! -/
theorem kissat10_modeV_step10_accel_closed :
    let rc := (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton).toNat
    rc = 20 ∧
    DeclAddOutcomeCastB7 (kissatPrefixBud rc 9) (kissatPrefixBud rc 9)
      (lkenvKissat9Mk rc) (kissatPrefixEnv rc 9) ocKissat10
      (.thmDecl (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap rc))
      budKissat10 budKissat10 lkenvKissat10Mk envKissat10 ocKissat10 ∧
    (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) := by
  have hrc : (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton).toNat = 20 := by
    rw [bvSolve_kissatUnsat_evalNativeBinRc_20]; rfl
  refine ⟨hrc, ?_, wfStd3CastB7_kissat10_consistent, ?_⟩
  · rw [hrc]
    exact (kissat10_defn_thm_declAddOutcomeCastB7 20).2.2.2
  · have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20
    have hcThm : envKissat10.constants vNameKissatUnsatOk =
        some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ := by
      change (envKissat10Param _ _ _ _ 20 20).constants vNameKissatUnsatOk = _
      rw [envKissat10Param_const_eq]; simp
    have h0 : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) []
        (.const vNameKissatUnsatOk [])
        ((vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20).instL []) :=
      .constDF hcThm rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokThm
    simpa [HasTypeCastB, vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using h0

/-! ## 3. Exact `#77 LoopCastB7` (`SfLoopStepSoundPrefixGuided`) & `MR 96` `PrefixInv` -/

/-- **Exact `#77 LoopCastB7` / `MR 96` Step-Indexed `PrefixInv` (`kissat10ModeVPrefixInv`)**:
matches `SfLoopStepSoundPrefixGuided` (`Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat →
Nat → Prop) → LkEnv → Spec.VEnv → Prop`) verbatim! Tracks `WFStd3CastB7`, `TrEnvCastB7`,
`EnvFreshAligned`, `Sort 0..8` `False` consistency for all `k ≥ 1`, and terminal `kissat_unsat_ok`
typing at `k = 10`! -/
@[expose] def kissat10ModeVPrefixInv :
    Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
    LkEnv → Spec.VEnv → Prop :=
  fun k budSub bud oc lkenv env =>
    k ≤ 10 ∧
    WFStd3CastB7 budSub bud env oc ∧
    TrEnvCastB7 budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧
    (env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    (k = 10 →
      env.constants vNameKissatUnsatOk =
        some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ ∧
      HasTypeCast env oc 0 [] (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20))

/-- Exact canonical-prefix meta invariant (`kissat10ExactPrefixInv`) bundling ALL meta-theory
(`WFStd3CastB7`, `TrEnvCastB7`, `EnvFreshAligned`, `DEnvModel boundedHierarchy8` +
`DOneCtorProjSem`, `GEnvModel boundedHierarchy8`, `DefEqsSynInvB InBound8`,
`DefEqsLamInvCastB InBound8`, `#69 CrMetaBaseWfB InBound8` with `0` `hStr2`, `StdNatPreludeOk`,
`¬ False` for `k ≥ 1`, and `HasTypeCastB ... budKissat10 envKissat10 ... vNameKissatUnsatOk` at
`k = 10`)! -/
@[expose] def kissat10ExactPrefixInv (ret : Nat) :
    Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
    LkEnv → Spec.VEnv → Prop :=
  fun k budSub bud oc lkenv env =>
    k ≤ 10 ∧
    budSub = kissatPrefixBud ret k ∧
    bud = kissatPrefixBud ret k ∧
    oc = kissatPrefixOc k ∧
    lkenv = kissatPrefixLkEnv ret k ∧
    env = kissatPrefixEnv ret k ∧
    WFStd3CastB7 budSub bud env oc ∧
    TrEnvCastB7 budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧
    (∃ M, DEnvModel boundedHierarchy8 bud env M ∧ DOneCtorProjSem boundedHierarchy8 M oc) ∧
    (∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U (fun _ => 1) M) ∧
    DefEqsSynInvB InBound8 bud env ∧
    DefEqsLamInvCastB InBound8 bud env oc ∧
    CrMetaBaseWfB InBound8 bud env (fun _ => 1) ∧
    StdNatPreludeOk bud env ∧
    (1 ≤ k → ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    (k = 10 →
      HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret))

/-- Full canonical meta-theory (`kissat10ExactPrefixInv`) holds unconditionally across ALL 11
prefixes `k = 0..10` for ANY `ret : Nat` (both Mode-V stub `ret = 0` and Mode-V faithful
`ret = 20`)! -/
theorem kissat10ExactPrefixInv_holds (ret k : Nat) (hk : k ≤ 10) :
    kissat10ExactPrefixInv ret k (kissatPrefixBud ret k) (kissatPrefixBud ret k)
      (kissatPrefixOc k) (kissatPrefixLkEnv ret k) (kissatPrefixEnv ret k) := by
  refine ⟨hk, rfl, rfl, rfl, rfl, rfl, wfStd3CastB7_kissatPrefix ret k,
    trEnvCastB7_kissatPrefix ret k hk, envFreshAligned_kissatPrefix ret k hk,
    dEnvModel_kissatPrefix ret k hk,
    fun U => ⟨_, gEnvModel_kissatPrefix ret k hk U (fun _ => 1) (fun _ _ => Nat.le_refl 1)⟩,
    defEqsSynInvB_kissatPrefix ret k hk, defEqsLamInvCastB_kissatPrefix ret k hk _,
    crMetaBaseWfB_kissatPrefix ret k hk, stdNatPreludeOk_kissatPrefix ret k hk,
    fun h1 => kissatPrefix_consistent ret k h1 hk, fun h10 => ?_⟩
  subst h10
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hcThm : (kissatPrefixEnv ret 10).constants vNameKissatUnsatOk =
      some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret⟩ := by
    change (envKissat10Param _ _ _ _ ret ret).constants vNameKissatUnsatOk = _
    rw [envKissat10Param_const_eq]; simp
  have h0 : HasTypeCastB InBound8 (kissatPrefixBud ret 10) (kissatPrefixEnv ret 10)
      (kissatPrefixOc 10) 0 (fun _ => 0) [] (.const vNameKissatUnsatOk [])
      ((vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).instL []) :=
    .constDF hcThm rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokThm
  simpa [HasTypeCastB, vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
    VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using h0

/-- Exact `#77` initial invariant (`hExtra0`) for full canonical `kissat10ExactPrefixInv ret`! -/
theorem kissat10ExactPrefixInv_zero (ret : Nat) :
    kissat10ExactPrefixInv ret 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty :=
  kissat10ExactPrefixInv_holds ret 0 (by decide)

/-- Terminal closure `kissat10ExactPrefixInv ret 10 → (¬ False ∧ HasTypeCastB ... kissat_unsat_ok)`
with BOTH `Sort 0..8` `False` consistency AND `HasTypeCastB` typing of `vNameKissatUnsatOk`! -/
theorem kissat10ExactPrefixInv_ten_closed {ret : Nat}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv}
    (h10 : kissat10ExactPrefixInv ret 10 budSub bud oc lkenv env) :
    WFStd3CastB7 budSub bud env oc ∧
    TrEnvCastB7 budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧
    (¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) :=
  ⟨h10.2.2.2.2.2.2.1, h10.2.2.2.2.2.2.2.1, h10.2.2.2.2.2.2.2.2.1,
    h10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide),
    h10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl⟩

/-- Exact `#77` initial invariant (`hExtra0`) for `kissat10ModeVPrefixInv`! -/
theorem kissat10ModeVPrefixInv_zero :
    kissat10ModeVPrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty :=
  ⟨by decide, wfStd3CastB7_kissatPrefix 20 0, trEnvCastB7_kissatPrefix 20 0 (by decide),
    envFreshAligned_kissatPrefix 20 0 (by decide),
    fun hF => by simp [Spec.VEnv.empty] at hF, fun h => by omega⟩

/-- **Unconditional Per-Step `PrefixInv k → DeclAddOutcomeCastB7 → PrefixInv (k + 1)`** across
ALL 10 steps `k = 0..9` of `kissat10MkDecls 20 20` (and for `k = 0..8`, ALSO on `kissat10MkDecls
0 20` / `bs_kissat_decls`!)! -/
theorem kissat10ModeVPrefixInv_step {k : Nat} (hk : k < 10) {d : LkDecl}
    (hd : (kissat10MkDecls 20 20)[k]? = some d)
    {budSub bud budSub' bud' : VBudget} {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    (_hPre : kissat10ModeVPrefixInv k budSub bud oc lkenv env)
    (hOut : DeclAddOutcomeCastB7 budSub bud lkenv env oc d budSub' bud' lkenv' env' oc') :
    kissat10ModeVPrefixInv (k + 1) budSub' bud' oc' lkenv' env' := by
  obtain ⟨hWF', hTr', hAl', _, hRest⟩ := hOut
  refine ⟨by omega, hWF', hTr', hAl', fun hF' => wfStd3CastB7_consistent hWF' hF', fun h10 => ?_⟩
  have hk9 : k = 9 := by omega
  subst hk9
  simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hd
  subst hd
  obtain ⟨_, _, _, ty', val', htrTy, _, hAdd⟩ := hRest
  have hTyEq := trExprS_thmTy_unique htrTy
  subst hTyEq
  cases hAdd with
  | thm _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hc : (env.addConstRaw vNameKissatUnsatOk
        ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩).constants
        vNameKissatUnsatOk =
        some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ := by
      simp [Spec.VEnv.addConstRaw]
    refine ⟨hc, ?_⟩
    have hInst : (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20).instL [] =
        vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 := by
      simp [vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
    have h0 : HasTypeCast (env.addConstRaw vNameKissatUnsatOk
        ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩) oc' 0 []
        (.const vNameKissatUnsatOk [])
        ((vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20).instL []) :=
      .constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil trivial
    rwa [hInst] at h0

/-- Terminal closure `PrefixInv 10 → (¬ False ∧ kissat_unsat_ok)`! -/
theorem kissat10ModeVPrefixInv_ten_closed
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv}
    (h10 : kissat10ModeVPrefixInv 10 budSub bud oc lkenv env) :
    WFStd3CastB7 budSub bud env oc ∧
    TrEnvCastB7 budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧
    (env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    env.constants vNameKissatUnsatOk =
      some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ ∧
    HasTypeCast env oc 0 [] (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) :=
  ⟨h10.2.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2.1,
    (h10.2.2.2.2.2 rfl).1, (h10.2.2.2.2.2 rfl).2⟩

/-- Projection from full canonical `kissat10ExactPrefixInv 20` into `#77`
`kissat10ModeVPrefixInv`. -/
theorem kissat10ExactPrefixInv_to_modeVPrefixInv {k : Nat}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv}
    (h : kissat10ExactPrefixInv 20 k budSub bud oc lkenv env) :
    kissat10ModeVPrefixInv k budSub bud oc lkenv env := by
  refine ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    fun hF => wfStd3CastB7_consistent h.2.2.2.2.2.2.1 hF, fun hk10 => ?_⟩
  subst hk10
  rcases h with ⟨_, rfl, rfl, rfl, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _⟩
  have hc : envKissat10.constants vNameKissatUnsatOk =
      some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ := by
    change (envKissat10Param _ _ _ _ 20 20).constants vNameKissatUnsatOk = _
    rw [envKissat10Param_const_eq]; simp
  refine ⟨hc, ?_⟩
  have hInst : (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20).instL [] =
      vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 := by
    simp [vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have h0 : HasTypeCast envKissat10 ocKissat10 0 [] (.const vNameKissatUnsatOk [])
      ((vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20).instL []) :=
    .constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil trivial
  rwa [hInst] at h0

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 kissat10MkDecls
#assert_std3 bs_kissat_decls_length
#assert_std3 kissat10MkDecls_length
#assert_std3 bs_kissat_decls_eq_mk_inducts
#assert_std3 obstruct_raw_bs_kissat_strVal_noChar
#assert_std3 obstruct_pure_cic_envKissat9ModeV_0_ne_20
#assert_std3 kissat10_step_addDeclCastB7
#assert_std3 kissat10_defn_thm_declAddOutcomeCastB7
#assert_std3 kissat10_modeV_step10_accel_closed
#assert_std3 kissat10ModeVPrefixInv
#assert_std3 kissat10ExactPrefixInv
#assert_std3 kissat10ExactPrefixInv_holds
#assert_std3 kissat10ExactPrefixInv_zero
#assert_std3 kissat10ExactPrefixInv_ten_closed
#assert_std3 kissat10ModeVPrefixInv_zero
#assert_std3 kissat10ModeVPrefixInv_step
#assert_std3 kissat10ModeVPrefixInv_ten_closed
#assert_std3 kissat10ExactPrefixInv_to_modeVPrefixInv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
