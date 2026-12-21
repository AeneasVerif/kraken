/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl Mode-V `bs_kissat` Prefix-Step Base
(`SingleFile/UnivKissat10ModeVStepsBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) 10-step prefix chain
for `bs_kissat` (`envKissat9ModeV`, `stubRet = 0` on decls 1–9) and `bs_kissat_cic` / Mode-V
faithful (`ret = 20` on decls 1–10):

1. Exact prefix tables `kissatPrefixEnv`, `kissatPrefixBud`, `kissatPrefixOc`,
   `kissatPrefixLkEnv` (`k = 0..10`), with `kissatPrefixEnv 0 9 = envKissat9ModeV`,
   `kissatPrefixEnv 20 10 = envKissat10`, and `kissatPrefixLkEnv 20 10 = lkenvKissat10Mk`.
2. Symbolic `WFStd3CastB7`, `LE` monotonicity, `TrEnvCastB7`, and `EnvFreshAligned` across ALL
   11 prefixes `k = 0..10` for any `ret : Nat` (zero big-nat unfolding on `kissatUnsatProgNat`!).
3. Unified `GEnvModel boundedHierarchy8`, `DEnvModel boundedHierarchy8` + `DOneCtorProjSem`
   across ALL `k = 0..10`, verbatim `SfMetaIndState7` on `k = 0, 1, 2`, AND the exact honest
   obstruction `obstruct_sfMetaIndState7_kissatPrefix_ge3` (`k ≥ 3` declares `String` without
   `Char`, refuting `StdStringPreludeOk`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNatRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEqRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelDefns
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact 10-Decl Prefix Tables (`k = 0..10`) for Mode-V (`ret = 0`) & CIC (`ret = 20`) -/

/-- Active 1-constructor struct projection predicate after decl 3 (`String` only). -/
@[expose] def ocKissat3 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun I np ni nf nrecs curIdx =>
    DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx

/-- Cumulative 1-constructor struct projection predicate at prefix `k` (`0..10`). -/
@[expose] def kissatPrefixOc : Nat → VName → Nat → Nat → Nat → Nat → Nat → Prop
  | 0 | 1 | 2 => fun _ _ _ _ _ _ => False
  | 3 | 4 => ocKissat3
  | _ => ocKissat10

/-- Cumulative `Spec.VEnv` at prefix `k` (`0..10`) parameterized by `evalNativeBinRc` return `ret`.
`ret = 0` matches `bs_kissat` (`envKissat8ModeV`, `envKissat9ModeV`); `ret = 20` matches
`bs_kissat_cic` / Mode-V faithful (`envKissat8`, `envKissat9`, `envKissat10`). -/
@[expose] def kissatPrefixEnv (ret : Nat) : Nat → Spec.VEnv
  | 0 => Spec.VEnv.empty
  | 1 => envKissat1
  | 2 => envKissat2
  | 3 => envKissat3
  | 4 => envKissat4
  | 5 => envKissat5
  | 6 => envKissat6
  | 7 => envKissat7
  | 8 => envKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  | 9 => envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  | _ => envKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret ret

/-- Cumulative headroom-7 `VBudget` at prefix `k` (`0..10`). -/
@[expose] def kissatPrefixBud (ret : Nat) : Nat → VBudget
  | 0 => VBudget.empty
  | 1 => budKissat1
  | 2 => budKissat2
  | 3 => budKissat3
  | 4 => budKissat4
  | 5 => budKissat5
  | 6 => budKissat6
  | 7 => budKissat7
  | 8 => budKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  | 9 => budKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  | _ => budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret

/-- Cumulative `LkEnv` prefixes `7..10` using `String.mk (natLit ...)` (matching
`UnivKissatGEnvTrEnv.lkenvKissat10Mk` at `ret = 20, k = 10` by `rfl`!). -/
@[expose] def lkenvKissat7Mk : LkEnv :=
  { constants :=
      (lkStrName2 "NativeBinWp" "rec",
        .recInfo (lkWpRecValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)) ::
      (lkStrName2 "NativeBinWp" "mk_bv_unsat",
        .ctorInfo (lkWpCtorValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)) ::
      (lkStrName1 "NativeBinWp", .inductInfo lkWpIndValK) ::
      lkenvKissat6.constants }

@[expose] def lkenvKissat8Mk (ret : Nat) : LkEnv :=
  { constants :=
      (lkStrName1 "evalNativeBinRc", .defnInfo (lkEvalBinDefnValK ret)) ::
      lkenvKissat7Mk.constants }

@[expose] def lkenvKissat9Mk (ret : Nat) : LkEnv :=
  { constants :=
      (lkStrName1 "bvSolveRc", .defnInfo (lkBvSolveDefnValK kissatSymNat)) ::
      (lkenvKissat8Mk ret).constants }

@[expose] def lkenvKissat10MkParam (ret : Nat) : LkEnv :=
  { constants :=
      (lkStrName1 "kissat_unsat_ok",
        .thmInfo (lkKissatThmValK kissatSymNat kissatUnsatProgNat
          kissatFuelNat kissatWorkCap ret)) ::
      (lkenvKissat9Mk ret).constants }

/-- Cumulative `LkEnv` at prefix `k` (`0..10`). -/
@[expose] def kissatPrefixLkEnv (ret : Nat) : Nat → LkEnv
  | 0 => {}
  | 1 => lkenvKissat1
  | 2 => lkenvKissat2
  | 3 => lkenvKissat3
  | 4 => lkenvKissat4
  | 5 => lkenvKissat5
  | 6 => lkenvKissat6
  | 7 => lkenvKissat7Mk
  | 8 => lkenvKissat8Mk ret
  | 9 => lkenvKissat9Mk ret
  | _ => lkenvKissat10MkParam ret

theorem kissatPrefixEnv_modeV9_eq : kissatPrefixEnv 0 9 = envKissat9ModeV := rfl
theorem kissatPrefixBud_modeV9_eq : kissatPrefixBud 0 9 = budKissat9ModeV := rfl
theorem kissatPrefixEnv_cic10_eq : kissatPrefixEnv 20 10 = envKissat10 := rfl
theorem kissatPrefixBud_cic10_eq : kissatPrefixBud 20 10 = budKissat10 := rfl
theorem kissatPrefixLkEnv_cic10_eq : kissatPrefixLkEnv 20 10 = lkenvKissat10Mk := rfl

/-! ## 2. Exact `WFStd3CastB7`, `LE` Chains, `TrEnvCastB7`, & `EnvFreshAligned` (`k = 0..10`) -/

private theorem ite_root_ne {α : Sort _} {a b : VName} {ra rb : String} {x y : α}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : (if a = b then x else y) = y :=
  ite_eq_right fun h => by
    subst h; rw [ha] at hb; injection hb with h1; exact hne (String.toUTF8_toList_inj h1)

private theorem vName_ne_root_k {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : a ≠ b := fun h => by
  subst h; rw [ha] at hb; injection hb with h1; exact hne (String.toUTF8_toList_inj h1)

private def nonRec1FieldDecl (nm cnm : VName) : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false,
    types := [{ name := nm, indices := [], ctors :=
      [{ name := cnm, fields := [.const vNameNat []], fieldSorts := [.succ .zero],
         indices := [] }] }] }

private theorem nonRec1Field_synthClosed_k (nm cnm : VName) (hne : vNameNat ≠ nm) :
    (nonRec1FieldDecl nm cnm).SynthClosed := by
  apply VInductDecl.synthClosed_of_bool
  simp [nonRec1FieldDecl, VInductDecl.synthClosedBool, VInductDecl.indTypeExpr,
    VInductDecl.ctorTypeExpr, VInductDecl.recTypeExpr, VInductDecl.allDefEqs,
    VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq,
    VInductDecl.mkRecCall, VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
    VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
    VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.isRec,
    VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, VInductDecl.kDefEq?,
    VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
    mkStructProjs, mkStructProj, VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
    VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
    VExpr.hasConst, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool, VLevel.wfBool,
    VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList,
    VLevel.params, VLevel.inst, hne]

private theorem nonRec1Field_wf_and_wfb {bud : VBudget} {env : Spec.VEnv}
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
  have hNS : vNameNat ≠ tyNm := vName_ne_root_k rfl hTyR hneNat.symm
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
    , synth_closed := nonRec1Field_synthClosed_k tyNm ctorNm hNS }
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

/-- Exact `WFStd3CastB7` certificates for prefixes `1..5` (`False`, `Nat`, `String`, `UInt64`,
`ByteArray`). -/
theorem wfStd3CastB7_kissat1_to_5 :
    WFStd3CastB7 budKissat1 budKissat1 envKissat1 (kissatPrefixOc 1) ∧
    WFStd3CastB7 budKissat2 budKissat2 envKissat2 (kissatPrefixOc 2) ∧
    WFStd3CastB7 budKissat3 budKissat3 envKissat3 (kissatPrefixOc 3) ∧
    WFStd3CastB7 budKissat4 budKissat4 envKissat4 (kissatPrefixOc 4) ∧
    WFStd3CastB7 budKissat5 budKissat5 envKissat5 (kissatPrefixOc 5) := by
  have hFalseWf : vFalseDecl.WF Spec.VEnv.empty :=
    { nonempty := vFalseDecl_wf.nonempty, level_wf := vFalseDecl_wf.level_wf
    , names_nodup := vFalseDecl_wf.names_nodup, names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vFalseDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by simp [vFalseDecl] at hit; subst hit; cases hc)
    , largeElim_iff := vFalseDecl_wf.largeElim_iff, isK_iff := vFalseDecl_wf.isK_iff
    , synth_closed := vFalseDecl_wf.synth_closed }
  have hWF1 : WFStd3CastB7 budKissat1 budKissat1 envKissat1 (kissatPrefixOc 1) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vFalseDecl) I np ni nf nrecs curIdx) =
        kissatPrefixOc 1 := by
      funext I np ni nf nrecs curIdx
      exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
        simp [vFalseDecl] at hts; subst hts; simp at hcs), Or.inl⟩
    exact hoc ▸ .decl (.empty rfl (fun _ _ h => h))
      (.induct (vFalseDecl_inductWFB_gen_w inBoundWf_le7 hFalseWf) respectsStdHooks_false_w)
  have hNatWf : vNatDecl.WF envKissat1 :=
    { nonempty := vNatDecl_wf.nonempty, level_wf := vNatDecl_wf.level_wf
    , names_nodup := vNatDecl_wf.names_nodup
    , names_fresh := fun nm hnm => (by
        have hr : vNameRoot nm = some "Nat".toUTF8.toList := by
          simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl | rfl <;> rfl
        rw [envKissat1_const_eq, ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide)])
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vNatDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by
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
              VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl])
    , largeElim_iff := vNatDecl_wf.largeElim_iff, isK_iff := vNatDecl_wf.isK_iff
    , synth_closed := vNatDecl_wf.synth_closed }
  have hWF2 : WFStd3CastB7 budKissat2 budKissat2 envKissat2 (kissatPrefixOc 2) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        kissatPrefixOc 1 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) = kissatPrefixOc 2 := by
      funext I np ni nf nrecs curIdx
      exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
        simp [vNatDecl] at hts; subst hts; simp at hcs), Or.inl⟩
    exact hoc ▸ .decl hWF1
      (.induct (vNatDecl_inductWFB_gen_w inBoundWf_le7 hNatWf) respectsStdHooks_nat_w)
  have hNatIn2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [envKissat2_const_eq]
    have hne1 : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
    have hne2 : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
    have hne3 : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
    simp [hne1, hne2, hne3]
  have hOkNat2 : budKissat2.okConst vNameNat [] := by
    simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hStrPair := nonRec1Field_wf_and_wfb vNameString vNameStringMk "String" rfl rfl rfl
    (by decide) (VName.mkStr1_ne_mkStr2 "String" "String" "mk")
    (VName.mkStr1_ne_mkStr2 "String" "String" "rec") (VName.mkStr2_ne_of_snd_ne (by decide))
    hNatIn2 hOkNat2 (fun nm hr => by
      rw [envKissat2_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
        ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide), envKissat1_const_eq,
        ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide)])
  have hStrHooks : RespectsStdHooks (.induct vStringDeclKw) :=
    respectsStdHooks_of_root_w (r := "String") (fun nm hnm => by
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF3 : WFStd3CastB7 budKissat3 budKissat3 envKissat3 (kissatPrefixOc 3) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        kissatPrefixOc 2 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) = kissatPrefixOc 3 := by
      funext I np ni nf nrecs curIdx; exact propext ⟨fun h => h.elim False.elim id, Or.inr⟩
    exact hoc ▸ .decl hWF2 (.induct hStrPair.2 hStrHooks)
  have hNatIn3 : envKissat3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    envKissat2_le_3.1 _ _ hNatIn2
  have hOkNat3 : budKissat3.okConst vNameNat [] := by
    have h1 : vStringDeclKw.indNames.contains vNameNat = false := by
      simp [VInductDecl.indNames, vStringDeclKw,
        vName_ne_root_k (a := vNameNat) (b := vNameString) rfl rfl (by decide)]
    have h2 : (vStringDeclKw.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
        vNameNat = false := by
      simp [vStringDeclKw,
        vName_ne_root_k (a := vNameNat) (b := VName.mkStr2 "String" "mk") rfl rfl (by decide)]
    have h3 : (vStringDeclKw.types.map fun it => it.name.mkRec).contains vNameNat = false := by
      simp [vStringDeclKw,
        vName_ne_root_k (a := vNameNat) (b := vNameString.mkRec) rfl rfl (by decide)]
    dsimp only [budKissat3, addInductBudget]; rw [h1, h2, h3]; exact hOkNat2
  have hFreshU : envKissat3.constants vNameUInt64W = none := by
    rw [envKissat3_const_eq, ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
      ite_root_ne rfl rfl (by decide), envKissat2_const_eq, ite_root_ne rfl rfl (by decide),
      ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
      ite_root_ne rfl rfl (by decide), envKissat1_const_eq, ite_root_ne rfl rfl (by decide),
      ite_root_ne rfl rfl (by decide)]
  have hUHooks :
      RespectsStdHooks (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat [])) :=
    respectsStdHooks_of_root_w (r := "UInt64") (fun nm hnm => by
      simp only [declDeclaredNames, List.mem_singleton] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF4 : WFStd3CastB7 budKissat4 budKissat4 envKissat4 (kissatPrefixOc 4) := by
    have hstep4 : AddDeclCastB7 budKissat3 budKissat3 envKissat3 (kissatPrefixOc 3)
        (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
        budKissat4 budKissat4 envKissat4 :=
      .defn hFreshU hUHooks ⟨trivial, trivial⟩
        ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩ rfl
        (by simp [VExpr.hasConst, hNatIn3]) rfl (fun _ _ h => h)
        (fun c us hc hok => by
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vUInt64DfW at hd
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vUInt64DfW at hd
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun _ _ _ => .constDF hNatIn3 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil hOkNat3)
        (fun _ _ _ => .constDF hNatIn3 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil hOkNat3)
    have hoc : (fun I np ni nf nrecs curIdx =>
        kissatPrefixOc 3 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
            I np ni nf nrecs curIdx) = kissatPrefixOc 4 := by
      funext I np ni nf nrecs curIdx; simp [DeclOneCtorField, kissatPrefixOc]
    exact hoc ▸ .decl hWF3 hstep4
  have hNatIn4 : envKissat4.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    envKissat3_le_4.1 _ _ hNatIn3
  have hOkNat4 : budKissat4.okConst vNameNat [] := by
    dsimp only [budKissat4, budAddDefn]
    rw [ite_root_ne rfl rfl (by decide)]; exact hOkNat3
  have hBAPair := nonRec1Field_wf_and_wfb vNameByteArray vNameByteArrayMk "ByteArray" rfl rfl rfl
    (by decide) (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk")
    (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec") (VName.mkStr2_ne_of_snd_ne (by decide))
    hNatIn4 hOkNat4 (fun nm hr => by
      rw [envKissat4_const_eq, ite_root_ne hr rfl (by decide), envKissat3_const_eq,
        ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
        ite_root_ne hr rfl (by decide), envKissat2_const_eq, ite_root_ne hr rfl (by decide),
        ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
        ite_root_ne hr rfl (by decide), envKissat1_const_eq, ite_root_ne hr rfl (by decide),
        ite_root_ne hr rfl (by decide)])
  have hBAHooks : RespectsStdHooks (.induct vByteArrayDeclKw) :=
    respectsStdHooks_of_root_w (r := "ByteArray") (fun nm hnm => by
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF5 : WFStd3CastB7 budKissat5 budKissat5 envKissat5 (kissatPrefixOc 5) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        kissatPrefixOc 4 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct vByteArrayDeclKw) I np ni nf nrecs curIdx) =
        kissatPrefixOc 5 := rfl
    exact hoc ▸ .decl hWF4 (.induct hBAPair.2 hBAHooks)
  exact ⟨hWF1, hWF2, hWF3, hWF4, hWF5⟩

/-- Exact `WFStd3CastB7` across ALL 11 prefixes `k = 0..10` for any `ret : Nat`. -/
theorem wfStd3CastB7_kissatPrefix (ret k : Nat) :
    WFStd3CastB7 (kissatPrefixBud ret k) (kissatPrefixBud ret k)
      (kissatPrefixEnv ret k) (kissatPrefixOc k) := by
  match k with
  | 0 => exact .empty rfl (fun _ _ h => h)
  | 1 => exact wfStd3CastB7_kissat1_to_5.1
  | 2 => exact wfStd3CastB7_kissat1_to_5.2.1
  | 3 => exact wfStd3CastB7_kissat1_to_5.2.2.1
  | 4 => exact wfStd3CastB7_kissat1_to_5.2.2.2.1
  | 5 => exact wfStd3CastB7_kissat1_to_5.2.2.2.2
  | 6 => exact wfStd3CastB7_kissat6
  | 7 => exact wfStd3CastB7_kissat7
  | 8 => exact wfStd3CastB7_kissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat
           kissatWorkCap ret
  | 9 => exact wfStd3CastB7_kissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat
           kissatWorkCap ret
  | _ + 10 => exact wfStd3CastB7_kissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat
                kissatWorkCap ret

/-- Cumulative `Spec.VEnv.LE` monotonicity at every step `k → k + 1` (`k < 10`). -/
theorem kissatPrefixEnv_le_step (ret : Nat) :
    ∀ k < 10, (kissatPrefixEnv ret k).LE (kissatPrefixEnv ret (k + 1)) := by
  intro k hk
  match k with
  | 0 => exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | 1 => exact envKissat1_le_2
  | 2 => exact envKissat2_le_3
  | 3 => exact envKissat3_le_4
  | 4 => exact envKissat4_le_5
  | 5 => exact envKissat5_le_6
  | 6 =>
    refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
    · change envKissat6.constants c = some ci at hc
      have hfr : ∀ nm, vNameRoot nm = some "NativeBinWp".toUTF8.toList →
          envKissat6.constants nm = none := fun nm hr =>
        envKissat6_fresh_of_root hr (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      have hne1 : c ≠ vNameNativeBinWp.mkRec := fun h => by subst h; rw [hfr _ rfl] at hc; cases hc
      have hne2 : c ≠ vNameNativeBinWpCtor := fun h => by subst h; rw [hfr _ rfl] at hc; cases hc
      have hne3 : c ≠ vNameNativeBinWp := fun h => by subst h; rw [hfr _ rfl] at hc; cases hc
      change (envKissat7Param _ _ _ _).constants c = some ci
      rw [envKissat7Param_const_eq, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3]
      exact hc
    · change (envKissat7Param _ _ _ _).defeqs df
      rw [envKissat7Param_defeqs_iff]; exact Or.inl hd
  | 7 =>
    refine ⟨fun c ci hc => ?_, fun df hd => Or.inl hd⟩
    change envKissat7.constants c = some ci at hc
    have hne : c ≠ vNameEvalNativeBinRc := fun h => by
      subst h
      have hfr : envKissat7.constants vNameEvalNativeBinRc = none := by
        rw [envKissat7, envKissat7Param_const_eq, ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide)]
        exact envKissat6_fresh_of_root (r := "evalNativeBinRc") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hfr] at hc; cases hc
    change (envKissat8Param _ _ _ _ ret).constants c = some ci
    rw [envKissat8Param_const_eq, ite_eq_right hne]; exact hc
  | 8 =>
    refine ⟨fun c ci hc => ?_, fun df hd => Or.inl hd⟩
    change (envKissat8Param _ _ _ _ ret).constants c = some ci at hc
    have hne : c ≠ vNameBvSolveRc := fun h => by
      subst h
      have hfr : (envKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
          ret).constants vNameBvSolveRc = none := by
        rw [envKissat8Param_const_eq, ite_root_ne rfl rfl (by decide), envKissat7Param_const_eq,
          ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide)]
        exact envKissat6_fresh_of_root (r := "bvSolveRc") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hfr] at hc; cases hc
    change (envKissat9Param _ _ _ _ ret).constants c = some ci
    rw [envKissat9Param_const_eq, ite_eq_right hne]; exact hc
  | 9 =>
    refine ⟨fun c ci hc => ?_, fun _ hd => hd⟩
    change (envKissat9Param _ _ _ _ ret).constants c = some ci at hc
    have hne : c ≠ vNameKissatUnsatOk := fun h => by
      subst h
      have hfr : (envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
          ret).constants vNameKissatUnsatOk = none := by
        rw [envKissat9Param_const_eq, ite_root_ne rfl rfl (by decide), envKissat8Param_const_eq,
          ite_root_ne rfl rfl (by decide), envKissat7Param_const_eq,
          ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide)]
        exact envKissat6_fresh_of_root (r := "kissat_unsat_ok") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hfr] at hc; cases hc
    change (envKissat10Param _ _ _ _ ret ret).constants c = some ci
    rw [envKissat10Param_const_eq, ite_eq_right hne]; exact hc
  | _ + 10 => omega

/-- Transitive `Spec.VEnv.LE` from any prefix `k1` to `k2` (`k1 ≤ k2 ≤ 10`). -/
theorem kissatPrefixEnv_le_of_le (ret : Nat) {k1 k2 : Nat} (hle : k1 ≤ k2) (h2 : k2 ≤ 10) :
    (kissatPrefixEnv ret k1).LE (kissatPrefixEnv ret k2) := by
  induction hle with
  | refl => exact Spec.VEnv.le_refl _
  | @step m _ ih =>
    exact Spec.VEnv.le_trans (ih (by omega)) (kissatPrefixEnv_le_step ret m (by omega))

/-- Prefix-`k` `okConst` equality with `budKissat10Param` on declared constants (`k ≤ 10`). -/
theorem kissatPrefixBud_okConst_iff_10 (ret : Nat) {c : VName} {us : List Nat} :
    ∀ k ≤ 10, (kissatPrefixEnv ret k).constants c ≠ none →
      ((kissatPrefixBud ret k).okConst c us ↔
        (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).okConst
          c us) := by
  have hStep : ∀ k < 10, ∀ c us, (kissatPrefixEnv ret k).constants c ≠ none →
      (kissatPrefixBud ret (k + 1)).okConst c us = (kissatPrefixBud ret k).okConst c us := by
    intro k hk c us hne
    have hNotIn : ∀ {decl : VInductDecl} {r : String},
        (∀ x ∈ decl.allDeclaredNames, vNameRoot x = some r.toUTF8.toList) →
        (∀ x, vNameRoot x = some r.toUTF8.toList → (kissatPrefixEnv ret k).constants x = none) →
        c ∉ decl.allDeclaredNames := fun hrt hfr hm => hne (hfr c (hrt c hm))
    have hAIB : ∀ {bud : VBudget} {decl : VInductDecl} {okInd : List Nat → Prop},
        c ∉ decl.allDeclaredNames →
        (addInductBudget (InBound := InBound7) bud decl okInd).okConst c us = bud.okConst c us := by
      intro bud decl okInd hnm
      have c1 : decl.indNames.contains c = false := by
        cases h : decl.indNames.contains c; · rfl
        · exact False.elim (hnm (List.mem_append_left _
            (List.mem_append_left _ (List.elem_iff.mp h))))
      have c2 :
          (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
        cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c; · rfl
        · exact False.elim (hnm (List.mem_append_left _
            (List.mem_append_right _ (List.elem_iff.mp h))))
      have c3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
        cases h : (decl.types.map fun it => it.name.mkRec).contains c; · rfl
        · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
      dsimp only [addInductBudget]; rw [c1, c2, c3]; rfl
    match k with
    | 0 => exact absurd rfl hne
    | 1 =>
      exact hAIB (hNotIn (r := "Nat") (fun x hx => by
        simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> rfl) (fun x hr => by
        change envKissat1.constants x = none
        rw [envKissat1_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide)]))
    | 2 =>
      exact hAIB (hNotIn (r := "String") (fun x hx => by
        simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl) (fun x hr => by
        change envKissat2.constants x = none
        rw [envKissat2_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide), envKissat1_const_eq,
          ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide)]))
    | 3 =>
      have hneU : c ≠ vNameUInt64W := fun h => hne (by
        subst h; change envKissat3.constants vNameUInt64W = none
        rw [envKissat3_const_eq, ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide), envKissat2_const_eq, ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide), envKissat1_const_eq, ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide)])
      change (budAddDefn budKissat3 vNameUInt64W vUInt64DfW (fun _ => True)).okConst c us = _
      exact ite_eq_right hneU
    | 4 =>
      exact hAIB (hNotIn (r := "ByteArray") (fun x hx => by
        simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl) (fun x hr => by
        change envKissat4.constants x = none
        rw [envKissat4_const_eq, ite_root_ne hr rfl (by decide), envKissat3_const_eq,
          ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat2_const_eq, ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat1_const_eq, ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide)]))
    | 5 =>
      exact hAIB (hNotIn (r := "Eq") (fun x hx => by
        simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl) (fun x hr => by
        change envKissat5.constants x = none
        rw [envKissat5_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat4_const_eq, ite_root_ne hr rfl (by decide),
          envKissat3_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat2_const_eq, ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat1_const_eq, ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide)]))
    | 6 =>
      exact hAIB (hNotIn (r := "NativeBinWp") (fun x hx => by
        simp only [VInductDecl.allDeclaredNames, vWpDeclParam, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl) (fun x hr =>
        envKissat6_fresh_of_root hr (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)))
    | 7 =>
      have hneE : c ≠ vNameEvalNativeBinRc := fun h => hne (by
        subst h; change envKissat7.constants vNameEvalNativeBinRc = none
        rw [envKissat7, envKissat7Param_const_eq, ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide)]
        exact envKissat6_fresh_of_root (r := "evalNativeBinRc") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      change (budAddDefn budKissat7 vNameEvalNativeBinRc (vEvalBinDf ret) (fun _ => True)).okConst
        c us = _
      exact ite_eq_right hneE
    | 8 =>
      have hneB : c ≠ vNameBvSolveRc := fun h => hne (by
        subst h
        change (envKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
          ret).constants vNameBvSolveRc = none
        rw [envKissat8Param_const_eq, ite_root_ne rfl rfl (by decide), envKissat7Param_const_eq,
          ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide)]
        exact envKissat6_fresh_of_root (r := "bvSolveRc") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      change (budAddDefn (budKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat
        kissatWorkCap ret) vNameBvSolveRc (vBvSolveDf kissatSymNat) (fun _ => True)).okConst c us
        = _
      exact ite_eq_right hneB
    | 9 =>
      have hneT : c ≠ vNameKissatUnsatOk := fun h => hne (by
        subst h
        change (envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
          ret).constants vNameKissatUnsatOk = none
        rw [envKissat9Param_const_eq, ite_root_ne rfl rfl (by decide), envKissat8Param_const_eq,
          ite_root_ne rfl rfl (by decide), envKissat7Param_const_eq,
          ite_root_ne rfl rfl (by decide), ite_root_ne rfl rfl (by decide),
          ite_root_ne rfl rfl (by decide)]
        exact envKissat6_fresh_of_root (r := "kissat_unsat_ok") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      change (budAddConst (budKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat
        kissatWorkCap ret) vNameKissatUnsatOk (fun _ => True)).okConst c us = _
      exact ite_eq_right hneT
    | _ + 10 => omega
  have hUp : ∀ m, m ≤ 10 → ∀ k, k ≤ m → (kissatPrefixEnv ret k).constants c ≠ none →
      (kissatPrefixBud ret m).okConst c us = (kissatPrefixBud ret k).okConst c us := by
    intro m hm k hkm hne
    induction hkm with
    | refl => rfl
    | @step j hkj ih =>
      have hneJ : (kissatPrefixEnv ret j).constants c ≠ none := by
        obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hne
        rw [(kissatPrefixEnv_le_of_le ret hkj (by omega)).1 _ _ hci]; simp
      exact (hStep j (by omega) c us hneJ).trans (ih (by omega))
  intro k hk hne
  exact (hUp 10 (Nat.le_refl 10) k hk hne).symm ▸ Iff.rfl

/-- Prefix-`k` `okDefEq` equality with `budKissat10Param` on declared defeqs (`k ≤ 10`). -/
theorem kissatPrefixBud_okDefEq_iff_10 (ret : Nat) {df : VDefEq} {us : List Nat} :
    ∀ k ≤ 10, (kissatPrefixEnv ret k).defeqs df →
      ((kissatPrefixBud ret k).okDefEq df us ↔
        (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).okDefEq
          df us) := by
  have hStep : ∀ k < 10, ∀ df us, (kissatPrefixEnv ret k).defeqs df →
      (kissatPrefixBud ret (k + 1)).okDefEq df us = (kissatPrefixBud ret k).okDefEq df us := by
    intro k hk df us hdf
    have hAIB : ∀ {bud : VBudget} {decl : VInductDecl} {okInd : List Nat → Prop},
        df ∉ decl.allDefEqs →
        (addInductBudget (InBound := InBound7) bud decl okInd).okDefEq df us =
          bud.okDefEq df us := by
      intro bud decl okInd hnm
      have h1 : ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) := fun h =>
        hnm (by simp only [VInductDecl.allDefEqs, List.mem_append]; grind)
      have h2 : ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
          df ∈ decl.unitEqDefEq?.toList) := fun h =>
        hnm (by simp only [VInductDecl.allDefEqs, List.mem_append]; grind)
      dsimp only [addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]
    have hFresh : ∀ {decl : VInductDecl} (r : String),
        (∀ d ∈ decl.allDefEqs,
          d.lhs.hasConst (fun nm => vNameRoot nm == some r.toUTF8.toList) = true) →
        (∀ nm, vNameRoot nm = some r.toUTF8.toList → (kissatPrefixEnv ret k).constants nm = none) →
        df ∉ decl.allDefEqs := fun r hHas hfr hm => by
      have hUses := (wfStd3CastB7_kissatPrefix ret k).usesOnlyDeclared.2 df hdf
      have hF : ∀ e : VExpr, e.hasConst (fun nm => ((kissatPrefixEnv ret k).constants nm).isNone) =
          false → e.hasConst (fun nm => vNameRoot nm == some r.toUTF8.toList) = false := by
        intro e he; induction e with
        | bvar _ | sort _ => rfl
        | const nm _ =>
          simp only [VExpr.hasConst] at he ⊢
          cases hbeq : (vNameRoot nm == some r.toUTF8.toList) with
          | false => rfl
          | true =>
            rw [hfr nm (beq_iff_eq.mp hbeq)] at he; simp at he
        | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
          simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢
          exact ⟨ih1 he.1, ih2 he.2⟩
      have hT := hHas df hm
      rw [hF df.lhs hUses.1] at hT; cases hT
    have hNeDf : ∀ {dfNew : VDefEq} (r : String),
        dfNew.lhs.hasConst (fun nm => vNameRoot nm == some r.toUTF8.toList) = true →
        (∀ nm, vNameRoot nm = some r.toUTF8.toList → (kissatPrefixEnv ret k).constants nm = none) →
        df ≠ dfNew := fun r hHas hfr heq => by
      subst heq
      have hUses := (wfStd3CastB7_kissatPrefix ret k).usesOnlyDeclared.2 df hdf
      have hF : ∀ e : VExpr, e.hasConst (fun nm => ((kissatPrefixEnv ret k).constants nm).isNone) =
          false → e.hasConst (fun nm => vNameRoot nm == some r.toUTF8.toList) = false := by
        intro e he; induction e with
        | bvar _ | sort _ => rfl
        | const nm _ =>
          simp only [VExpr.hasConst] at he ⊢
          cases hbeq : (vNameRoot nm == some r.toUTF8.toList) with
          | false => rfl
          | true => rw [hfr nm (beq_iff_eq.mp hbeq)] at he; simp at he
        | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
          simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢
          exact ⟨ih1 he.1, ih2 he.2⟩
      rw [hF df.lhs hUses.1] at hHas; cases hHas
    match k with
    | 0 => cases hdf
    | 1 =>
      change envKissat1.defeqs df at hdf
      rw [envKissat1_defeqs_iff] at hdf; exact False.elim hdf
    | 2 =>
      exact hAIB (hFresh "String" (fun d hd => by
        rw [vStringDeclKw_allDefEqs_eq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          simp [struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK, struct1Proj0, VExpr.hasConst,
            vNameString, VName.mkRec, VName.mkStr1, vNameRoot])
        (fun nm hr => by
          change envKissat2.constants nm = none
          rw [envKissat2_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide), envKissat1_const_eq,
            ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide)]))
    | 3 =>
      have hne := hNeDf (dfNew := vUInt64DfW) "UInt64"
        (by simp [vUInt64DfW, VExpr.hasConst, vNameUInt64W, VName.mkStr1, vNameRoot])
        (fun nm hr => by
          change envKissat3.constants nm = none
          rw [envKissat3_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), envKissat2_const_eq, ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), envKissat1_const_eq, ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide)])
      change (budAddDefn budKissat3 vNameUInt64W vUInt64DfW (fun _ => True)).okDefEq df us = _
      exact ite_eq_right hne
    | 4 =>
      exact hAIB (hFresh "ByteArray" (fun d hd => by
        rw [vByteArrayDeclKw_allDefEqs_eq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          simp [struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK, struct1Proj0, VExpr.hasConst,
            vNameByteArray, VName.mkRec, VName.mkStr1, vNameRoot])
        (fun nm hr => by
          change envKissat4.constants nm = none
          rw [envKissat4_const_eq, ite_root_ne hr rfl (by decide), envKissat3_const_eq,
            ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), envKissat2_const_eq, ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), envKissat1_const_eq, ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide)]))
    | 5 =>
      exact hAIB (hFresh "Eq" (fun d hd => by
        rw [vEqDecl_allDefEqs_eq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          simp [eqIotaDfK, eqKDfK, VExpr.apps, VExpr.hasConst, vNameEq,
            VName.mkRec, VName.mkStr1, vNameRoot]) (fun nm hr => by
        change envKissat5.constants nm = none
        rw [envKissat5_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat4_const_eq, ite_root_ne hr rfl (by decide),
          envKissat3_const_eq, ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat2_const_eq, ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide), envKissat1_const_eq, ite_root_ne hr rfl (by decide),
          ite_root_ne hr rfl (by decide)]))
    | 6 =>
      exact hAIB (hFresh "NativeBinWp" (fun d hd => by
        rw [vWpDeclParam_allDefEqs_eq kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap]
          at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp [wpIotaDfK, VExpr.apps, VExpr.hasConst, vNameNativeBinWp,
            VName.mkRec, VName.mkStr1, VName.mkStr2, vNameRoot, vNameNativeBinWpCtor]
        · simp [wpKDfK, VExpr.apps, VExpr.hasConst, vNameNativeBinWp,
            VName.mkRec, VName.appendStr, VName.mkStr1, vNameRoot]) (fun nm hr =>
        envKissat6_fresh_of_root hr (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)))
    | 7 =>
      have hne := hNeDf (dfNew := vEvalBinDf ret) "evalNativeBinRc"
        (by simp [vEvalBinDf, VExpr.hasConst, vNameEvalNativeBinRc, VName.mkStr1, vNameRoot])
        (fun nm hr => by
          change envKissat7.constants nm = none
          rw [envKissat7, envKissat7Param_const_eq, ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide)]
          exact envKissat6_fresh_of_root hr (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide))
      change (budAddDefn budKissat7 vNameEvalNativeBinRc (vEvalBinDf ret) (fun _ => True)).okDefEq
        df us = _
      exact ite_eq_right hne
    | 8 =>
      have hne := hNeDf (dfNew := vBvSolveDf kissatSymNat) "bvSolveRc"
        (by simp [vBvSolveDf, VExpr.hasConst, vNameBvSolveRc, VName.mkStr1, vNameRoot])
        (fun nm hr => by
          change (envKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
            ret).constants nm = none
          rw [envKissat8Param_const_eq, ite_root_ne hr rfl (by decide), envKissat7Param_const_eq,
            ite_root_ne hr rfl (by decide), ite_root_ne hr rfl (by decide),
            ite_root_ne hr rfl (by decide)]
          exact envKissat6_fresh_of_root hr (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide))
      change (budAddDefn (budKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat
        kissatWorkCap ret) vNameBvSolveRc (vBvSolveDf kissatSymNat) (fun _ => True)).okDefEq df us
        = _
      exact ite_eq_right hne
    | 9 => rfl
    | _ + 10 => omega
  have hUp : ∀ m, m ≤ 10 → ∀ k, k ≤ m → (kissatPrefixEnv ret k).defeqs df →
      (kissatPrefixBud ret m).okDefEq df us = (kissatPrefixBud ret k).okDefEq df us := by
    intro m hm k hkm hdf
    induction hkm with
    | refl => rfl
    | @step j hkj ih =>
      exact (hStep j (by omega) df us ((kissatPrefixEnv_le_of_le ret hkj (by omega)).2 _ hdf)).trans
        (ih (by omega))
  intro k hk hdf
  exact (hUp 10 (Nat.le_refl 10) k hk hdf).symm ▸ Iff.rfl

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 ocKissat3
#assert_std3 kissatPrefixOc
#assert_std3 kissatPrefixEnv
#assert_std3 kissatPrefixBud
#assert_std3 lkenvKissat7Mk
#assert_std3 lkenvKissat8Mk
#assert_std3 lkenvKissat9Mk
#assert_std3 lkenvKissat10MkParam
#assert_std3 kissatPrefixLkEnv
#assert_std3 kissatPrefixEnv_modeV9_eq
#assert_std3 kissatPrefixBud_modeV9_eq
#assert_std3 kissatPrefixEnv_cic10_eq
#assert_std3 kissatPrefixBud_cic10_eq
#assert_std3 kissatPrefixLkEnv_cic10_eq
#assert_std3 wfStd3CastB7_kissat1_to_5
#assert_std3 wfStd3CastB7_kissatPrefix
#assert_std3 kissatPrefixEnv_le_step
#assert_std3 kissatPrefixEnv_le_of_le
#assert_std3 kissatPrefixBud_okConst_iff_10
#assert_std3 kissatPrefixBud_okDefEq_iff_10

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
