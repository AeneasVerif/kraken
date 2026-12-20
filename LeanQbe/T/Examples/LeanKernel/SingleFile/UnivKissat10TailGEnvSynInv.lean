/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvDefn
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessInv
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Unconditional `DefEqsSynInvB` & Environment Classification
(`SingleFile/UnivKissat10TailGEnvSynInv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) bridge connecting `PropK4Cfg` directly
to `vNativeBinWpDecl` (`rfl`!), classifying all 22 constants and all 8 defeq blocks of
`envKissat10` / `budKissat10`, and proving **`defEqsSynInvB_kissat10`** unconditionally (0 hyps!)
across ALL 10 declarations of `bs_kissat` (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`,
`NativeBinWp`, `evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvSynInv

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvProp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvDefn

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvSynInv leaked arch imports: {arch.toList}"

private def vNameRootS : VName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => vNameRootS p
  | .num p _ => vNameRootS p

private theorem toUTF8_ne_of_str_ne_s {a b : String} (h : a ≠ b) :
    a.toUTF8.toList ≠ b.toUTF8.toList := fun heq =>
  VName.mkStr1_ne_of_ne h (congrArg (VName.str .anonymous) heq)

private theorem vName_ne_of_root_s {a b : VName} {ra rb : String}
    (ha : vNameRootS a = some ra.toUTF8.toList)
    (hb : vNameRootS b = some rb.toUTF8.toList) (hne : ra ≠ rb) : a ≠ b := fun heq =>
  toUTF8_ne_of_str_ne_s hne (Option.some.inj (by rw [← ha, heq, hb]))

private theorem beq_root_true_s {nm : VName} {r : String}
    (h : vNameRootS nm = some r.toUTF8.toList) : (vNameRootS nm == some r.toUTF8.toList) =
      true := by
  rw [h]; simp

private theorem beq_root_false_s {nm : VName} {ra rb : String}
    (h : vNameRootS nm = some ra.toUTF8.toList) (hne : ra ≠ rb) :
    (vNameRootS nm == some rb.toUTF8.toList) = false := by
  rw [h]; exact beq_false_of_ne (fun heq => toUTF8_ne_of_str_ne_s hne (Option.some.inj heq))

private theorem addDefEqList_defeqs_iff_s (ds : List VDefEq) (env : Spec.VEnv) (df : VDefEq) :
    (env.addDefEqList ds).defeqs df ↔ env.defeqs df ∨ df ∈ ds := Iff.rfl

private theorem addInduct_defeqs_iff_s (decl : VInductDecl) (env : Spec.VEnv) (df : VDefEq) :
    (decl.addInduct env).defeqs df ↔ env.defeqs df ∨ df ∈ decl.allDefEqs := by
  unfold VInductDecl.addInduct
  rw [addDefEqList_defeqs_iff_s]
  have h1 : ∀ (l : List VInductType) (e : Spec.VEnv), (l.foldl (fun (acc : Spec.VEnv)
      (it : VInductType) => acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) e).defeqs =
      e.defeqs := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro e; exact ih _
  have h2 : ∀ (l : List VInductType) (e : Spec.VEnv), (l.foldl (fun (acc : Spec.VEnv)
      (it : VInductType) => it.ctors.foldl (fun acc' c =>
        acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc) e).defeqs =
          e.defeqs := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons it _ ih =>
      intro e; rw [List.foldl_cons, ih]
      induction it.ctors generalizing e with
      | nil => rfl
      | cons _ _ ihc => exact ihc _
  have h3 : ∀ (d : Nat) (l : List VInductType) (e : Spec.VEnv),
      (VInductDecl.addRecs.go decl d e l).defeqs = e.defeqs := by
    intro d l; induction l generalizing d with
    | nil => intro _; rfl
    | cons _ _ ih => intro e; exact ih _ _
  simp only [VInductDecl.addRecs, VInductDecl.addCtors, VInductDecl.addIndTypes, h3, h2, h1]

private theorem addDefEqList_const_eq_s (ds : List VDefEq) (e : Spec.VEnv) :
    (e.addDefEqList ds).constants = e.constants := rfl

private theorem app_const_trNatLit_wf_s (c : VName) (n : Nat) :
    (VExpr.app (.const c []) (trNatLit n)).WF 0 0 :=
  ⟨⟨(fun _ h => by cases h), (trNatLit_wf 0 0 n).1⟩, ⟨trivial, (trNatLit_wf 0 0 n).2⟩⟩

private theorem vNatDecl_allDefEqs_eq_s :
    let mT : VExpr := .forallE (.const vNameNat []) (.sort (.param 0))
    let zT : VExpr := .app (.bvar 0) (.const vNameNatZero [])
    let sT : VExpr := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
    let df0 : VDefEq := ⟨1,
      .lam mT (.lam zT (.lam sT (VExpr.apps (.const vNameNat.mkRec [.param 0])
        [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []]))),
      .lam mT (.lam zT (.lam sT (.bvar 1))),
      .forallE mT (.forallE zT (.forallE sT (.app (.bvar 2) (.const vNameNatZero []))))⟩
    let df1 : VDefEq := ⟨1,
      .lam mT (.lam zT (.lam sT (.lam (.const vNameNat [])
        (VExpr.apps (.const vNameNat.mkRec [.param 0])
          [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)])))),
      .lam mT (.lam zT (.lam sT (.lam (.const vNameNat [])
        (.app (.app (.bvar 1) (.bvar 0))
          (VExpr.apps (.const vNameNat.mkRec [.param 0])
            [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))),
      .forallE mT (.forallE zT (.forallE sT (.forallE (.const vNameNat [])
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))⟩
    vNatDecl.allDefEqs = [df0, df1] ∧
    vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) =
      .forallE mT (.forallE zT (.forallE sT (.forallE (.const vNameNat [])
        (.app (.bvar 3) (.bvar 0))))) := by
  have h1 : vNatDecl.allDefEqs =
      [vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
         ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)),
       vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
         ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))] := by
    simp [vNatDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.kDefEq?,
      VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct]
  constructor
  · rw [h1]
    simp [vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars, VInductDecl.mkRecCall,
      VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
      VInductDecl.hasIndOcc, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indNames, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams,
      VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
  · simp [vNatDecl, VInductDecl.recTypeExpr, VInductDecl.elimLevel,
      VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
      VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
      VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
      VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls,
      VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]

private theorem vNonRecNat1Field_shapes_s {I C : VName} (hINeN : I ≠ vNameNat) :
    let F : VExpr := .const vNameNat []
    let decl : VInductDecl :=
      { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
        types := [{ name := I, indices := []
                    ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero],
                                indices := [] }] }] }
    let mT : VExpr := .forallE (.const I []) (.sort (.param 0))
    let minT : VExpr := .forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0)))
    let iotaDf : VDefEq :=
      ⟨1, .lam mT (.lam minT (.lam F (.app (.app (.app (.const I.mkRec [.param 0]) (.bvar 2))
            (.bvar 1)) (.app (.const C []) (.bvar 0))))),
          .lam mT (.lam minT (.lam F (.app (.bvar 1) (.bvar 0)))),
          .forallE mT (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0)))))⟩
    let projE (sE : VExpr) : VExpr :=
      .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F)) (.lam F (.bvar 0))) sE
    let etaDf : VDefEq :=
      ⟨0, .lam (.const I []) (.bvar 0),
          .lam (.const I []) (.app (.const C []) (projE (.bvar 0))),
          .forallE (.const I []) (.const I [])⟩
    let projDf : VDefEq :=
      ⟨0, .lam F (projE (.app (.const C []) (.bvar 0))), .lam F (.bvar 0), .forallE F F⟩
    decl.recTypeExpr 0
      { name := I, indices := [],
        ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] } =
      .forallE mT (.forallE minT (.forallE (.const I []) (.app (.bvar 2) (.bvar 0)))) ∧
    decl.iotaDefEqs = [iotaDf] ∧
    decl.allDefEqs = [iotaDf, etaDf, projDf] := by
  intro F decl mT minT iotaDf projE etaDf projDf
  have hFNoI : F.hasConst (fun n => [I].contains n) = false := by
    simp [F, VExpr.hasConst, hINeN.symm]
  have hRecF : decl.recFieldsOf
      { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf
    dsimp only [decl]; simp [VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames,
      F, VExpr.hasConst, hINeN.symm]
  have hNrs : decl.isNonRecStruct = true := by
    unfold VInductDecl.isNonRecStruct VInductDecl.isRec VInductDecl.hasIndOcc VInductDecl.indNames
    dsimp only [decl]; simpa using hFNoI
  have hm1 : decl.minorTele = [minT] := by
    simp [VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
      VInductDecl.allCtors.go, VInductDecl.numParams, hRecF, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VExpr.instL, decl, minT, F]
  have hRecTyEq : decl.recTypeExpr 0
      { name := I, indices := [],
        ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] } =
      .forallE mT (.forallE minT (.forallE (.const I []) (.app (.bvar 2) (.bvar 0)))) := by
    unfold VInductDecl.recTypeExpr; rw [hm1]; rfl
  have hIotaEq : decl.iotaDefEqs = [iotaDf] := by
    have h0 : decl.iotaDefEqs = [decl.mkIotaDefEq 0 0
        { name := I, indices := [],
          ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }
        { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] := rfl
    rw [h0]; unfold VInductDecl.mkIotaDefEq; rw [hm1, hRecF]
    simp [decl, VInductDecl.recUvars, VInductDecl.numParams, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.elimLevel, VInductDecl.indLvlsInRec,
      VInductDecl.shiftRec, VInductDecl.allCtors, VInductDecl.allCtors.go, VLevel.params,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
      iotaDf, mT, minT, F]
  have hEtaEq : decl.structEtaDefEq? = some etaDf := by
    unfold VInductDecl.structEtaDefEq?; rw [hNrs]
    simp [decl, mkStructProjs, VInductDecl.numParams, VInductDecl.indLvls,
      VLevel.params, VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.instList, VExpr.instL, etaDf, projE, F]
  have hProjEq : decl.projRedDefEqs = [projDf] := by
    unfold VInductDecl.projRedDefEqs; rw [hNrs]
    simp [decl, mkStructProjs, mkStructProj, VInductDecl.numParams, VInductDecl.indLvls,
      VLevel.params, VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.instList, VExpr.instL, VExpr.liftN, projDf, projE, F]
  have hAllEq : decl.allDefEqs = [iotaDf, etaDf, projDf] := by
    have hK : decl.kDefEq? = none := rfl
    have hU : decl.unitEqDefEq? = none := by
      simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, decl]
    rw [VInductDecl.allDefEqs, hIotaEq, hK, hEtaEq, hProjEq, hU]; rfl
  exact ⟨hRecTyEq, hIotaEq, hAllEq⟩

private theorem vInduct_allDefEqs_hasRoot_s :
    (∀ x ∈ vEqDecl.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootS n == some "Eq".toUTF8.toList) = true) ∧
    (∀ x ∈ vByteArrayDeclKw.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootS n == some "Eq".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootS n == some "ByteArray".toUTF8.toList) = true) ∧
    (∀ x ∈ vStringDeclKw.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootS n == some "Eq".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootS n == some "ByteArray".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootS n == some "String".toUTF8.toList) = true) ∧
    (∀ x ∈ vNatDecl.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootS n == some "Eq".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootS n == some "ByteArray".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootS n == some "String".toUTF8.toList) = false) := by
  have hEqT : (vNameRootS vNameEq == some "Eq".toUTF8.toList) = true := beq_root_true_s rfl
  have hEqRT : (vNameRootS vNameEq.mkRec == some "Eq".toUTF8.toList) = true := beq_root_true_s rfl
  have hEqRfT : (vNameRootS vNameEqRefl == some "Eq".toUTF8.toList) = true := beq_root_true_s rfl
  have hBAT : (vNameRootS vNameByteArrayW == some "ByteArray".toUTF8.toList) = true :=
    beq_root_true_s rfl
  have hBART : (vNameRootS vNameByteArrayW.mkRec == some "ByteArray".toUTF8.toList) = true :=
    beq_root_true_s rfl
  have hBAMT : (vNameRootS vNameByteArrayMkW == some "ByteArray".toUTF8.toList) = true :=
    beq_root_true_s rfl
  have hStrT : (vNameRootS vNameString == some "String".toUTF8.toList) = true := beq_root_true_s rfl
  have hStrRT : (vNameRootS vNameString.mkRec == some "String".toUTF8.toList) = true :=
    beq_root_true_s rfl
  have hStrMT : (vNameRootS vNameStringMkW == some "String".toUTF8.toList) = true :=
    beq_root_true_s rfl
  have hNF : ∀ {r : String}, r ≠ "Nat" →
      (vNameRootS vNameNat == some r.toUTF8.toList) = false ∧
      (vNameRootS vNameNatZero == some r.toUTF8.toList) = false ∧
      (vNameRootS vNameNatSucc == some r.toUTF8.toList) = false ∧
      (vNameRootS vNameNat.mkRec == some r.toUTF8.toList) = false := fun hne =>
    ⟨beq_root_false_s rfl hne.symm, beq_root_false_s rfl hne.symm,
     beq_root_false_s rfl hne.symm, beq_root_false_s rfl hne.symm⟩
  have hBAF : ∀ {r : String}, r ≠ "ByteArray" →
      (vNameRootS vNameByteArrayW == some r.toUTF8.toList) = false ∧
      (vNameRootS vNameByteArrayMkW == some r.toUTF8.toList) = false ∧
      (vNameRootS vNameByteArrayW.mkRec == some r.toUTF8.toList) = false := fun hne =>
    ⟨beq_root_false_s rfl hne.symm, beq_root_false_s rfl hne.symm, beq_root_false_s rfl hne.symm⟩
  have hStrF : ∀ {r : String}, r ≠ "String" →
      (vNameRootS vNameString == some r.toUTF8.toList) = false ∧
      (vNameRootS vNameStringMkW == some r.toUTF8.toList) = false ∧
      (vNameRootS vNameString.mkRec == some r.toUTF8.toList) = false := fun hne =>
    ⟨beq_root_false_s rfl hne.symm, beq_root_false_s rfl hne.symm, beq_root_false_s rfl hne.symm⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [vEqDecl_allDefEqs_eq, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      simp only [eqIotaDfG, eqKDfG, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.hasConst,
        hEqT, hEqRT, hEqRfT, Bool.or_true, Bool.or_false]
  · have hAllBA := (vNonRecNat1Field_shapes_s (I := vNameByteArrayW) (C := vNameByteArrayMkW)
      (vName_ne_of_root_s (ra := "ByteArray") (rb := "Nat") rfl rfl (by decide))).2.2
    have hEqBA : vByteArrayDeclKw.allDefEqs = _ := hAllBA
    rw [hEqBA, List.mem_cons, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [VExpr.hasConst, hBAT, hBART, hBAMT,
        (hNF (r := "Eq") (by decide)).1, (hBAF (r := "Eq") (by decide)).1,
        (hBAF (r := "Eq") (by decide)).2.1, (hBAF (r := "Eq") (by decide)).2.2,
        Bool.or_true, Bool.true_or, Bool.or_false, and_self]
  · have hAllStr := (vNonRecNat1Field_shapes_s (I := vNameString) (C := vNameStringMkW)
      (vName_ne_of_root_s (ra := "String") (rb := "Nat") rfl rfl (by decide))).2.2
    have hEqStr : vStringDeclKw.allDefEqs = _ := hAllStr
    rw [hEqStr, List.mem_cons, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [VExpr.hasConst, hStrT, hStrRT, hStrMT,
        (hNF (r := "Eq") (by decide)).1, (hStrF (r := "Eq") (by decide)).1,
        (hStrF (r := "Eq") (by decide)).2.1, (hStrF (r := "Eq") (by decide)).2.2,
        (hNF (r := "ByteArray") (by decide)).1, (hStrF (r := "ByteArray") (by decide)).1,
        (hStrF (r := "ByteArray") (by decide)).2.1, (hStrF (r := "ByteArray") (by decide)).2.2,
        Bool.or_true, Bool.true_or, Bool.or_false, and_self]
  · rw [vNatDecl_allDefEqs_eq_s.1, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.hasConst,
        (hNF (r := "Eq") (by decide)).1, (hNF (r := "Eq") (by decide)).2.1,
        (hNF (r := "Eq") (by decide)).2.2.1, (hNF (r := "Eq") (by decide)).2.2.2,
        (hNF (r := "ByteArray") (by decide)).1, (hNF (r := "ByteArray") (by decide)).2.1,
        (hNF (r := "ByteArray") (by decide)).2.2.1, (hNF (r := "ByteArray") (by decide)).2.2.2,
        (hNF (r := "String") (by decide)).1, (hNF (r := "String") (by decide)).2.1,
        (hNF (r := "String") (by decide)).2.2.1, (hNF (r := "String") (by decide)).2.2.2,
        Bool.or_false, and_self]

public section

/-! ## 1. `PropK4Cfg` Instance for `vNativeBinWpDecl` (`rfl`!) -/

/-- Exact `PropK4Cfg` instantiation for `bs_kissat`'s Declaration 7 (`NativeBinWp`). -/
@[expose] def nativeBinWpCfg (eSym eB0 eB1 eWork : VExpr) : PropK4Cfg where
  indNm := vNameNativeBinWpW
  ctorNm := vNameNativeBinWpCtorW
  ty0 := .const vNameString []
  ty1 := .const vNameByteArrayW []
  ty2 := .const vNameByteArrayW []
  ty3 := .const vNameUInt64W []
  e0 := eSym
  e1 := eB0
  e2 := eB1
  e3 := eWork

/-- Definitional (`rfl`) identity between `(nativeBinWpCfg ...).decl` and `vNativeBinWpDecl`! -/
theorem nativeBinWpCfg_decl_eq (eSym eB0 eB1 eWork : VExpr) :
    (nativeBinWpCfg eSym eB0 eB1 eWork).decl = vNativeBinWpDecl eSym eB0 eB1 eWork := rfl

/-- Concrete `bs_kissat` `PropK4Cfg` (`eSymK, eB0K, eB1K, eWorkK`). -/
@[expose] def nativeBinWpCfgK : PropK4Cfg := nativeBinWpCfg eSymK eB0K eB1K eWorkK

theorem nativeBinWpCfgK_decl_eq : nativeBinWpCfgK.decl = vNativeBinWpDeclK := rfl

theorem nativeBinWpCfgK_wf : PropK4WF nativeBinWpCfgK where
  ty0 := ⟨(fun _ h => by cases h), trivial⟩
  ty1 := ⟨(fun _ h => by cases h), trivial⟩
  ty2 := ⟨(fun _ h => by cases h), trivial⟩
  ty3 := ⟨(fun _ h => by cases h), trivial⟩
  e0 := app_const_trNatLit_wf_s vNameStringMkW kissatSymNat
  e1 := app_const_trNatLit_wf_s vNameByteArrayMkW kissatUnsatProgNat
  e2 := app_const_trNatLit_wf_s vNameByteArrayMkW kissatFuelNat
  e3 := trNatLit_wf 0 0 kissatWorkCap

/-! ## 2. Exhaustive Constant, DefEq, and Budget Classification of `envKissat10` -/

/-- Prefix 1–5 constant predicate (13 constants of `envKissat5`: `False`..`ByteArray`). -/
@[expose] def isKissatPrefix5Const (c : VName) : Prop :=
  c = stdFalseName ∨ c = stdFalseName.mkRec ∨
  c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc ∨ c = vNameNat.mkRec ∨
  c = vNameString ∨ c = vNameStringMkW ∨ c = vNameString.mkRec ∨
  c = vNameUInt64W ∨
  c = vNameByteArrayW ∨ c = vNameByteArrayMkW ∨ c = vNameByteArrayW.mkRec

/-- Tail 6–10 constant predicate (9 constants of `envKissat10 \ envKissat5`:
`Eq`..`kissat_unsat_ok`). -/
@[expose] def isKissatTail5Const (c : VName) : Prop :=
  c = vNameEq ∨ c = vNameEqRefl ∨ c = vNameEq.mkRec ∨
  c = vNameNativeBinWpW ∨ c = vNameNativeBinWpCtorW ∨ c = vNameNativeBinWpW.mkRec ∨
  c = vNameEvalNativeBinRcW ∨ c = vNameBvSolveRcW ∨ c = vNameKissatUnsatOkW

/-- Exhaustive 22-constant classification of `envKissat10.constants c = some ci`! -/
theorem envKissat10_constants_cases {c : VName} {ci : VConstant}
    (hc : envKissat10.constants c = some ci) :
    isKissatPrefix5Const c ∨ isKissatTail5Const c := by
  by_cases h10 : c = vNameKissatUnsatOkW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h10))))))))
  dsimp only [envKissat10, Spec.VEnv.addConstRaw] at hc; rw [ite_eq_right h10] at hc
  by_cases h9 : c = vNameBvSolveRcW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))
  dsimp only [envKissat9, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc; rw [ite_eq_right
    h9] at hc
  by_cases h8 : c = vNameEvalNativeBinRcW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
  dsimp only [envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc; rw [ite_eq_right
    h8] at hc
  rw [envKissat7, ← nativeBinWpCfgK_decl_eq, nativeBinWpCfgK.decl_constants_eq
    nativeBinWpCfgK_wf] at hc
  dsimp only [nativeBinWpCfgK, nativeBinWpCfg] at hc
  by_cases h7r : c = vNameNativeBinWpW.mkRec
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7r))))))
  by_cases h7c : c = vNameNativeBinWpCtorW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7c)))))
  by_cases h7i : c = vNameNativeBinWpW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7i))))
  simp only [h7r, h7c, h7i, ↓reduceIte] at hc
  rw [envKissat6, vEqDecl_constants_eq] at hc
  by_cases h6r : c = vNameEq.mkRec
  · exact Or.inr (Or.inr (Or.inr (Or.inl h6r)))
  by_cases h6c : c = vNameEqRefl
  · exact Or.inr (Or.inr (Or.inl h6c))
  by_cases h6i : c = vNameEq
  · exact Or.inr (Or.inl h6i)
  rw [ite_eq_right h6r, ite_eq_right h6c, ite_eq_right h6i] at hc
  left
  have h5_c : ∀ e, (vByteArrayDeclKw.addInduct e).constants c =
      if c = vNameByteArrayW.mkRec then some ⟨1, vByteArrayDeclKw.recTypeExpr 0
        (vByteArrayDeclKw.types[0]'(by decide))⟩
      else if c = vNameByteArrayMkW then some ⟨0, .forallE (.const vNameNat [])
        (.const vNameByteArrayW [])⟩
      else if c = vNameByteArrayW then some ⟨0, .sort (.succ .zero)⟩
      else e.constants c := fun e => by
    rw [VInductDecl.addInduct, addDefEqList_const_eq_s]; rfl
  rw [envKissat5, h5_c] at hc
  by_cases h5r : c = vNameByteArrayW.mkRec
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr h5r)))))))))))
  by_cases h5c : c = vNameByteArrayMkW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h5c)))))))))))
  by_cases h5i : c = vNameByteArrayW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h5i))))))))))
  rw [ite_eq_right h5r, ite_eq_right h5c, ite_eq_right h5i] at hc
  by_cases h4 : c = vNameUInt64W
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))))
  dsimp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc; rw [ite_eq_right
    h4] at hc
  have h3_c : ∀ e, (vStringDeclKw.addInduct e).constants c =
      if c = vNameString.mkRec then some ⟨1, vStringDeclKw.recTypeExpr 0
        (vStringDeclKw.types[0]'(by decide))⟩
      else if c = vNameStringMkW then some ⟨0, .forallE (.const vNameNat []) (.const vNameString
        [])⟩
      else if c = vNameString then some ⟨0, .sort (.succ .zero)⟩
      else e.constants c := fun e => by
    rw [VInductDecl.addInduct, addDefEqList_const_eq_s]; rfl
  rw [envKissat3, h3_c] at hc
  by_cases h3r : c = vNameString.mkRec
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3r))))))))
  by_cases h3c : c = vNameStringMkW
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3c)))))))
  by_cases h3i : c = vNameString
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3i))))))
  rw [ite_eq_right h3r, ite_eq_right h3c, ite_eq_right h3i] at hc
  have h2_c : ∀ e, (vNatDecl.addInduct e).constants c =
      if c = vNameNat.mkRec then some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else e.constants c := fun e => by
    rw [VInductDecl.addInduct, addDefEqList_const_eq_s]; rfl
  rw [envKissat2, h2_c] at hc
  by_cases h2r : c = vNameNat.mkRec
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2r)))))
  by_cases h2s : c = vNameNatSucc
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2s))))
  by_cases h2z : c = vNameNatZero
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2z)))
  by_cases h2i : c = vNameNat
  · exact Or.inr (Or.inr (Or.inl h2i))
  rw [ite_eq_right h2r, ite_eq_right h2s, ite_eq_right h2z, ite_eq_right h2i] at hc
  have h1_c : ∀ e, (vFalseDecl.addInduct e).constants c =
      if c = stdFalseName.mkRec then some ⟨1, vFalseDecl.recTypeExpr 0 (vFalseDecl.types[0]'(by
        decide))⟩
      else if c = stdFalseName then some ⟨0, .sort .zero⟩
      else e.constants c := fun e => by
    rw [VInductDecl.addInduct, addDefEqList_const_eq_s]; rfl
  rw [envKissat1, h1_c] at hc
  by_cases h1r : c = stdFalseName.mkRec
  · exact Or.inr (Or.inl h1r)
  by_cases h1i : c = stdFalseName
  · exact Or.inl h1i
  rw [ite_eq_right h1r, ite_eq_right h1i] at hc; cases hc

/-- `False.rec` constant & budget facts in `envKissat10` / `budKissat10`. -/
theorem envKissat10_falseRec_cert :
    envKissat10.constants stdFalseName.mkRec =
      some ⟨1, .forallE (.forallE (.const stdFalseName []) (.sort (.param 0)))
        (.forallE (.const stdFalseName []) (.app (.bvar 1) (.bvar 0)))⟩ ∧
    budKissat10.okConst stdFalseName [] ∧
    (∀ u, budKissat10.okConst stdFalseName.mkRec [u] ↔ u ≤ 7) := by
  have h1 : ∀ c, (vFalseDecl.addInduct Spec.VEnv.empty).constants c =
      if c = stdFalseName.mkRec then
        some ⟨1, .forallE (.forallE (.const stdFalseName []) (.sort (.param 0)))
          (.forallE (.const stdFalseName []) (.app (.bvar 1) (.bvar 0)))⟩
      else if c = stdFalseName then some ⟨0, .sort .zero⟩
      else none := fun c => by
    rw [VInductDecl.addInduct, addDefEqList_const_eq_s]; rfl
  have hNe : ∀ (nm : VName) (r : String), vNameRootS nm = some r.toUTF8.toList → r ≠ "False" →
      stdFalseName.mkRec ≠ nm := fun nm r hr hne =>
    vName_ne_of_root_s (ra := "False") (rb := r) rfl hr hne.symm
  have hConst : envKissat10.constants stdFalseName.mkRec =
      some ⟨1, .forallE (.forallE (.const stdFalseName []) (.sort (.param 0)))
        (.forallE (.const stdFalseName []) (.app (.bvar 1) (.bvar 0)))⟩ := by
    dsimp only [envKissat10, envKissat9, envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
    rw [ite_eq_right (hNe vNameKissatUnsatOkW "kissat_unsat_ok" rfl (by decide)),
      ite_eq_right (hNe vNameBvSolveRcW "bvSolveRc" rfl (by decide)),
      ite_eq_right (hNe vNameEvalNativeBinRcW "evalNativeBinRc" rfl (by decide))]
    rw [envKissat7, ← nativeBinWpCfgK_decl_eq, nativeBinWpCfgK.decl_constants_eq nativeBinWpCfgK_wf]
    dsimp only [nativeBinWpCfgK, nativeBinWpCfg]
    simp only [hNe vNameNativeBinWpW.mkRec "NativeBinWp" rfl (by decide),
      hNe vNameNativeBinWpCtorW "NativeBinWp" rfl (by decide),
      hNe vNameNativeBinWpW "NativeBinWp" rfl (by decide), ↓reduceIte]
    rw [envKissat6, vEqDecl_constants_eq,
      ite_eq_right (hNe vNameEq.mkRec "Eq" rfl (by decide)),
      ite_eq_right (hNe vNameEqRefl "Eq" rfl (by decide)),
      ite_eq_right (hNe vNameEq "Eq" rfl (by decide))]
    have h5c : (vByteArrayDeclKw.addInduct envKissat4).constants stdFalseName.mkRec =
        envKissat4.constants stdFalseName.mkRec := by
      rw [VInductDecl.addInduct, addDefEqList_const_eq_s]
      simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
        VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, vByteArrayDeclKw,
        show stdFalseName.mkRec ≠ VName.mkStr1 "ByteArray" from hNe vNameByteArrayW "ByteArray" rfl
          (by decide),
        show stdFalseName.mkRec ≠ VName.mkStr2 "ByteArray" "mk" from hNe vNameByteArrayMkW
          "ByteArray" rfl (by decide),
        show stdFalseName.mkRec ≠ (VName.mkStr1 "ByteArray").mkRec from hNe vNameByteArrayW.mkRec
          "ByteArray" rfl (by decide)]
    have h3c : (vStringDeclKw.addInduct envKissat2).constants stdFalseName.mkRec =
        envKissat2.constants stdFalseName.mkRec := by
      rw [VInductDecl.addInduct, addDefEqList_const_eq_s]
      simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
        VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, vStringDeclKw,
        hNe vNameString "String" rfl (by decide),
        show stdFalseName.mkRec ≠ VName.mkStr2 "String" "mk" from hNe vNameStringMkW "String" rfl
          (by decide),
        hNe vNameString.mkRec "String" rfl (by decide)]
    have h2c : (vNatDecl.addInduct envKissat1).constants stdFalseName.mkRec =
        envKissat1.constants stdFalseName.mkRec := by
      rw [VInductDecl.addInduct, addDefEqList_const_eq_s]
      simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
        VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, vNatDecl,
        hNe vNameNat "Nat" rfl (by decide), hNe vNameNatZero "Nat" rfl (by decide),
        hNe vNameNatSucc "Nat" rfl (by decide), hNe vNameNat.mkRec "Nat" rfl (by decide)]
    rw [envKissat5, h5c]; dsimp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
    rw [ite_eq_right (hNe vNameUInt64W "UInt64" rfl (by decide)), envKissat3, h3c, envKissat2, h2c,
      envKissat1, h1]
    simp
  have hBudStep : ∀ c us, (vNameRootS c = some "False".toUTF8.toList) →
      (budKissat10.okConst c us ↔ budKissat1.okConst c us) := fun c us hrc => by
    have hNeC : ∀ (nm : VName) (r : String), vNameRootS nm = some r.toUTF8.toList → r ≠ "False" →
        c ≠ nm := fun nm r hr hne => vName_ne_of_root_s (ra := "False") (rb := r) hrc hr hne.symm
    have hNotIn : ∀ (ns : List VName), (∀ x ∈ ns, c ≠ x) → c ∉ ns := fun ns h hm => h c hm rfl
    dsimp only [budKissat10, budKissat9, budKissat8, budAddConst, budAddDefn]
    rw [ite_eq_right (hNeC vNameKissatUnsatOkW "kissat_unsat_ok" rfl (by decide)),
      ite_eq_right (hNeC vNameBvSolveRcW "bvSolveRc" rfl (by decide)),
      ite_eq_right (hNeC vNameEvalNativeBinRcW "evalNativeBinRc" rfl (by decide))]
    dsimp only [budKissat7, budKissat6, budKissat5, budKissat4, budKissat3, budKissat2,
      addInductBudget, budAddDefn]
    have hWp : (vNativeBinWpDeclK.indNames.contains c ||
        (vNativeBinWpDeclK.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) =
          false ∧
        (vNativeBinWpDeclK.types.map fun it => it.name.mkRec).contains c = false := by
      simp [VInductDecl.indNames, vNativeBinWpDeclK, vNativeBinWpDecl,
        hNeC vNameNativeBinWpW "NativeBinWp" rfl (by decide),
        hNeC vNameNativeBinWpCtorW "NativeBinWp" rfl (by decide),
        hNeC vNameNativeBinWpW.mkRec "NativeBinWp" rfl (by decide)]
    have hEq : (vEqDecl.indNames.contains c ||
        (vEqDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false ∧
        (vEqDecl.types.map fun it => it.name.mkRec).contains c = false := by
      simp [VInductDecl.indNames, vEqDecl,
        hNeC vNameEq "Eq" rfl (by decide), hNeC vNameEqRefl "Eq" rfl (by decide),
        hNeC vNameEq.mkRec "Eq" rfl (by decide)]
    have hBA : (vByteArrayDeclKw.indNames.contains c ||
        (vByteArrayDeclKw.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) =
          false ∧
        (vByteArrayDeclKw.types.map fun it => it.name.mkRec).contains c = false := by
      simp [VInductDecl.indNames, vByteArrayDeclKw,
        show c ≠ VName.mkStr1 "ByteArray" from hNeC vNameByteArrayW "ByteArray" rfl (by decide),
        show c ≠ VName.mkStr2 "ByteArray" "mk" from hNeC vNameByteArrayMkW "ByteArray" rfl
          (by decide),
        show c ≠ (VName.mkStr1 "ByteArray").mkRec from hNeC vNameByteArrayW.mkRec "ByteArray" rfl
          (by decide)]
    have hStr : (vStringDeclKw.indNames.contains c ||
        (vStringDeclKw.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false ∧
        (vStringDeclKw.types.map fun it => it.name.mkRec).contains c = false := by
      simp [VInductDecl.indNames, vStringDeclKw,
        hNeC vNameString "String" rfl (by decide),
        show c ≠ VName.mkStr2 "String" "mk" from hNeC vNameStringMkW "String" rfl (by decide),
        hNeC vNameString.mkRec "String" rfl (by decide)]
    have hNat : (vNatDecl.indNames.contains c ||
        (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false ∧
        (vNatDecl.types.map fun it => it.name.mkRec).contains c = false := by
      simp [VInductDecl.indNames, vNatDecl,
        hNeC vNameNat "Nat" rfl (by decide), hNeC vNameNatZero "Nat" rfl (by decide),
        hNeC vNameNatSucc "Nat" rfl (by decide), hNeC vNameNat.mkRec "Nat" rfl (by decide)]
    simp only [hWp.1, hWp.2, hEq.1, hEq.2, hBA.1, hBA.2, hStr.1, hStr.2, hNat.1, hNat.2,
      Bool.false_eq_true, ↓reduceIte, ite_eq_right (hNeC vNameUInt64W "UInt64" rfl (by decide))]
  have hNeFR : stdFalseName ≠ stdFalseName.mkRec := fun h => by cases h
  refine ⟨hConst, (hBudStep stdFalseName [] rfl).mpr (by
      dsimp only [budKissat1, addInductBudget]
      simp [VInductDecl.indNames, vFalseDecl, stdFalseName, vNameFalse]),
    fun u => ?_⟩
  rw [hBudStep stdFalseName.mkRec [u] rfl]
  dsimp only [budKissat1, addInductBudget]
  have hFne : (VName.mkStr1 "False").mkRec ≠ VName.mkStr1 "False" := fun h => by cases h
  simp [VInductDecl.indNames, vFalseDecl, stdFalseName, vNameFalse, hFne, elimUnivOfRec, InBound7]

/-- Exhaustive 8-block classification of `envKissat10.defeqs df`! -/
theorem envKissat10_defeqs_cases {df : VDefEq} (hd : envKissat10.defeqs df) :
    df = vBvSolveRcDfK ∨ df = vEvalNativeBinRcDfK ∨
    df ∈ vNativeBinWpDeclK.allDefEqs ∨ df ∈ vEqDecl.allDefEqs ∨
    df ∈ vByteArrayDeclKw.allDefEqs ∨ df = vUInt64DfW ∨
    df ∈ vStringDeclKw.allDefEqs ∨ df ∈ vNatDecl.allDefEqs := by
  change envKissat9.defeqs df at hd
  rcases hd with h8 | rfl
  · change envKissat8.defeqs df at h8
    rcases h8 with h7 | rfl
    · change envKissat7.defeqs df at h7
      rw [envKissat7, addInduct_defeqs_iff_s] at h7
      rcases h7 with h6 | hWp
      · rw [envKissat6, addInduct_defeqs_iff_s] at h6
        rcases h6 with h5 | hEq
        · rw [envKissat5, addInduct_defeqs_iff_s] at h5
          rcases h5 with h4 | hBA
          · change envKissat4.defeqs df at h4
            rcases h4 with h3 | rfl
            · change envKissat3.defeqs df at h3
              rw [envKissat3, addInduct_defeqs_iff_s] at h3
              rcases h3 with h2 | hStr
              · rw [envKissat2, addInduct_defeqs_iff_s] at h2
                rcases h2 with h1 | hNat
                · rw [envKissat1, addInduct_defeqs_iff_s] at h1
                  rcases h1 with h0 | hF
                  · exact False.elim h0
                  · exact False.elim (List.not_mem_nil hF)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hNat))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hStr))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBA))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
      · exact Or.inr (Or.inr (Or.inl hWp))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- Exact `budKissat10.okDefEq` backward projection across all 5 inductive defeq blocks! -/
theorem budKissat10_okDefEq_bounds {df : VDefEq} {us : List Nat} :
    (df ∈ vNativeBinWpDeclK.allDefEqs → ∀ uE, us = [uE] → budKissat10.okDefEq df us → uE ≤ 7) ∧
    (df ∈ vEqDecl.allDefEqs → ∀ uE u, us = [uE, u] → budKissat10.okDefEq df us → u ≤ 5 ∧ uE ≤ 7) ∧
    (df ∈ vByteArrayDeclKw.iotaDefEqs → ∀ uE, us = [uE] → budKissat10.okDefEq df us → uE ≤ 7) ∧
    (df ∈ vStringDeclKw.iotaDefEqs → ∀ uE, us = [uE] → budKissat10.okDefEq df us → uE ≤ 7) ∧
    (df ∈ vNatDecl.allDefEqs → ∀ uE, us = [uE] → budKissat10.okDefEq df us → uE ≤ 7) := by
  have hConstNotMem : ∀ (df0 : VDefEq) (c : VName) (ls : List VLevel), df0.lhs = .const c ls →
      ∀ (d : VInductDecl), df0 ∉ d.allDefEqs := fun df0 c ls hlc d hm => by
    obtain ⟨h1, h2⟩ := const_lhs_not_in_induct_defeqs hlc d
    simp only [VInductDecl.allDefEqs, List.mem_append] at hm
    rcases hm with (((hm | hm) | hm) | hm) | hm
    · exact h1 (Or.inl hm)
    · exact h1 (Or.inr hm)
    · exact h2 (Or.inl hm)
    · exact h2 (Or.inr (Or.inl hm))
    · exact h2 (Or.inr (Or.inr hm))
  have hNeEv : ∀ (d : VInductDecl), df ∈ d.allDefEqs → df ≠ vEvalNativeBinRcDfK := fun d hm h =>
    hConstNotMem vEvalNativeBinRcDfK _ _ rfl d (h ▸ hm)
  have hNeBv : ∀ (d : VInductDecl), df ∈ d.allDefEqs → df ≠ vBvSolveRcDfK := fun d hm h =>
    hConstNotMem vBvSolveRcDfK _ _ rfl d (h ▸ hm)
  have hNeU64 : ∀ (d : VInductDecl), df ∈ d.allDefEqs → df ≠ vUInt64DfW := fun d hm h =>
    hConstNotMem vUInt64DfW _ _ rfl d (h ▸ hm)
  have hBack7 : ∀ (d : VInductDecl), df ∈ d.allDefEqs → budKissat10.okDefEq df us →
      budKissat7.okDefEq df us := fun d hm hok => by
    change budKissat9.okDefEq df us at hok
    dsimp only [budKissat9, budAddDefn] at hok; rw [ite_eq_right (hNeBv d hm)] at hok
    dsimp only [budKissat8, budAddDefn] at hok; rw [ite_eq_right (hNeEv d hm)] at hok; exact hok
  have hBack6 : envKissat6.defeqs df → budKissat7.okDefEq df us → budKissat6.okDefEq df us := by
    intro hd6 hok7
    obtain ⟨_, _, _, _, hWpWFB, _⟩ := envKissat10_wf7_cert
    obtain ⟨_, h1, h2⟩ := dAddInduct_old_defeq_not_mem envKissat6_prefix_cert.1.usesOnlyDeclared
      hWpWFB.wf hd6
    dsimp only [budKissat7, addInductBudget] at hok7
    rw [ite_eq_right h1, ite_eq_right h2] at hok7; exact hok7
  have hNotMem : ∀ {d1 d2 : VInductDecl} {r2 : String},
      (∀ x ∈ d1.allDefEqs, x.lhs.hasConst (fun n => vNameRootS n == some r2.toUTF8.toList) =
        false) →
      (∀ x ∈ d2.allDefEqs, x.lhs.hasConst (fun n => vNameRootS n == some r2.toUTF8.toList) = true) →
      df ∈ d1.allDefEqs →
      ¬ (df ∈ d2.iotaDefEqs ∨ df ∈ d2.kDefEq?.toList) ∧
      ¬ (df ∈ d2.structEtaDefEq?.toList ∨ df ∈ d2.projRedDefEqs ∨ df ∈ d2.unitEqDefEq?.toList) := by
    intro d1 d2 r2 h1 h2 hm
    have hnot : df ∉ d2.allDefEqs := fun h => by
      have ha := h1 df hm; have hb := h2 df h; rw [ha] at hb; cases hb
    refine ⟨fun h => hnot (by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        rcases h with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))),
      fun h => hnot (by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        rcases h with h | h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)⟩
  obtain ⟨hEqT, hBA_all, hStr_all, hNat_all⟩ := vInduct_allDefEqs_hasRoot_s
  refine ⟨fun hm uE hus hok => ?_, fun hm uE u hus hok => ?_, fun hm uE hus hok => ?_,
    fun hm uE hus hok => ?_, fun hm uE hus hok => ?_⟩
  · subst hus
    have h7 := hBack7 vNativeBinWpDeclK hm hok
    have hIK : df ∈ vNativeBinWpDeclK.iotaDefEqs ∨ df ∈ vNativeBinWpDeclK.kDefEq?.toList := by
      have h1 : vNativeBinWpDeclK.structEtaDefEq? = none := by
        simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, vNativeBinWpDeclK,
          vNativeBinWpDecl]
      have h2 : vNativeBinWpDeclK.projRedDefEqs = [] := by
        simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, vNativeBinWpDeclK,
          vNativeBinWpDecl]
      have h3 : vNativeBinWpDeclK.unitEqDefEq? = none := by
        simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vNativeBinWpDeclK,
          vNativeBinWpDecl]
      simpa only [VInductDecl.allDefEqs, h1, h2, h3, Option.toList_none, List.append_nil,
        List.mem_append] using hm
    dsimp only [budKissat7, addInductBudget] at h7; rw [ite_eq_left hIK] at h7
    simpa [elimUnivOfRec, vNativeBinWpDeclK, vNativeBinWpDecl, InBound7] using h7.2
  · subst hus
    have h6 := hBack6 ((addInduct_defeqs_iff_s vEqDecl envKissat5 df).mpr (Or.inr hm))
      (hBack7 vEqDecl hm hok)
    have hIK : df ∈ vEqDecl.iotaDefEqs ∨ df ∈ vEqDecl.kDefEq?.toList := by
      have h1 : vEqDecl.structEtaDefEq? = none := rfl
      have h2 : vEqDecl.projRedDefEqs = [] := rfl
      have h3 : vEqDecl.unitEqDefEq? = none := rfl
      simpa only [VInductDecl.allDefEqs, h1, h2, h3, Option.toList_none, List.append_nil,
        List.mem_append] using hm
    dsimp only [budKissat6, addInductBudget] at h6; rw [ite_eq_left hIK] at h6
    exact ⟨by simpa [usIndOfRec, vEqDecl, okLe5] using h6.1,
           by simpa [elimUnivOfRec, vEqDecl, InBound7] using h6.2⟩
  · subst hus
    have hmA : df ∈ vByteArrayDeclKw.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
    have h6 := hBack6 ((addInduct_defeqs_iff_s vEqDecl envKissat5 df).mpr
      (Or.inl ((addInduct_defeqs_iff_s vByteArrayDeclKw envKissat4 df).mpr (Or.inr hmA))))
      (hBack7 vByteArrayDeclKw hmA hok)
    obtain ⟨h1, h2⟩ := hNotMem (fun x hx => (hBA_all x hx).1) hEqT hmA
    dsimp only [budKissat6, addInductBudget] at h6; rw [ite_eq_right h1, ite_eq_right h2] at h6
    dsimp only [budKissat5, addInductBudget] at h6; rw [ite_eq_left (Or.inl hm)] at h6
    simpa [elimUnivOfRec, vByteArrayDeclKw, InBound7] using h6.2
  · subst hus
    have hmA : df ∈ vStringDeclKw.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
    have h6 := hBack6 ((addInduct_defeqs_iff_s vEqDecl envKissat5 df).mpr (Or.inl
      ((addInduct_defeqs_iff_s vByteArrayDeclKw envKissat4 df).mpr (Or.inl (Or.inl
        ((addInduct_defeqs_iff_s vStringDeclKw envKissat2 df).mpr (Or.inr hmA)))))))
      (hBack7 vStringDeclKw hmA hok)
    obtain ⟨h1, h2⟩ := hNotMem (fun x hx => (hStr_all x hx).1) hEqT hmA
    obtain ⟨h3, h4⟩ := hNotMem (fun x hx => (hStr_all x hx).2.1) (fun x hx => (hBA_all x hx).2) hmA
    dsimp only [budKissat6, addInductBudget] at h6; rw [ite_eq_right h1, ite_eq_right h2] at h6
    dsimp only [budKissat5, addInductBudget] at h6; rw [ite_eq_right h3, ite_eq_right h4] at h6
    dsimp only [budKissat4, budAddDefn] at h6; rw [ite_eq_right (hNeU64 vStringDeclKw hmA)] at h6
    dsimp only [budKissat3, addInductBudget] at h6; rw [ite_eq_left (Or.inl hm)] at h6
    simpa [elimUnivOfRec, vStringDeclKw, InBound7] using h6.2
  · subst hus
    have h6 := hBack6 ((addInduct_defeqs_iff_s vEqDecl envKissat5 df).mpr (Or.inl
      ((addInduct_defeqs_iff_s vByteArrayDeclKw envKissat4 df).mpr (Or.inl (Or.inl
        ((addInduct_defeqs_iff_s vStringDeclKw envKissat2 df).mpr (Or.inl
          ((addInduct_defeqs_iff_s vNatDecl envKissat1 df).mpr (Or.inr hm)))))))))
      (hBack7 vNatDecl hm hok)
    obtain ⟨h1, h2⟩ := hNotMem (fun x hx => (hNat_all x hx).1) hEqT hm
    obtain ⟨h3, h4⟩ := hNotMem (fun x hx => (hNat_all x hx).2.1) (fun x hx => (hBA_all x hx).2) hm
    obtain ⟨h5, h6'⟩ := hNotMem (fun x hx => (hNat_all x hx).2.2) (fun x hx =>
      (hStr_all x hx).2.2) hm
    dsimp only [budKissat6, addInductBudget] at h6; rw [ite_eq_right h1, ite_eq_right h2] at h6
    dsimp only [budKissat5, addInductBudget] at h6; rw [ite_eq_right h3, ite_eq_right h4] at h6
    dsimp only [budKissat4, budAddDefn] at h6; rw [ite_eq_right (hNeU64 vNatDecl hm)] at h6
    dsimp only [budKissat3, addInductBudget] at h6; rw [ite_eq_right h5, ite_eq_right h6'] at h6
    have hI : df ∈ vNatDecl.iotaDefEqs := by
      have h1' : vNatDecl.kDefEq? = none := rfl
      have h2' : vNatDecl.structEtaDefEq? = none := by
        simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, vNatDecl]
      have h3' : vNatDecl.projRedDefEqs = [] := by
        simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, vNatDecl]
      have h4' : vNatDecl.unitEqDefEq? = none := by
        simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vNatDecl]
      simpa only [VInductDecl.allDefEqs, h1', h2', h3', h4', Option.toList_none,
        List.append_nil] using hm
    dsimp only [budKissat2, addInductBudget] at h6; rw [ite_eq_left (Or.inl hI)] at h6
    simpa [elimUnivOfRec, vNatDecl, InBound7] using h6.2

/-! ## 3. Compact `DefEqsSynInvB` Helpers for `vNatDecl` & `vNonRec1Field` (`String`/`ByteArray`) -/

/-- `DefEqsSynInvB` defeq obligations for `vNatDecl` (`iota0`, `iotaS`)! -/
theorem vNatDecl_defeqs_synInvB {bud : VBudget} {env : Spec.VEnv}
    (hN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hNZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hNS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hNRec : env.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩)
    (hOk : ∀ df uE, df ∈ vNatDecl.allDefEqs → bud.okDefEq df [uE] →
      InBound8 (uE + 1) ∧ bud.okConst vNameNat [] ∧ bud.okConst vNameNatZero [] ∧
      bud.okConst vNameNatSucc [] ∧ bud.okConst vNameNat.mkRec [uE])
    {df : VDefEq} (hm : df ∈ vNatDecl.allDefEqs) :
    ((∀ l, df.lhs ≠ .sort l) ∧ (∀ l, df.rhs ≠ .sort l)) ∧
    ((∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B)) ∧
    ((∀ f a, df.lhs ≠ .app f a) ∧ (∀ f a, df.rhs ≠ .app f a)) ∧
    (∀ us, us.length = df.uvars → bud.okDefEq df us →
      ((∀ c ls, df.lhs = .const c ls → ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
          (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls) ∧
       (∀ c ls, df.rhs = .const c ls → ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
          (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls)) ∧
      (let v0 := fun i => us.getD i 0
       (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
          df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
       (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
          df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound8 bud env df.uvars v0 [A] b B))) := by
  let mT : VExpr := .forallE (.const vNameNat []) (.sort (.param 0))
  let zT : VExpr := .app (.bvar 0) (.const vNameNatZero [])
  let sT : VExpr := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
    (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
  let df0 : VDefEq := ⟨1,
    .lam mT (.lam zT (.lam sT (VExpr.apps (.const vNameNat.mkRec [.param 0])
      [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []]))),
    .lam mT (.lam zT (.lam sT (.bvar 1))),
    .forallE mT (.forallE zT (.forallE sT (.app (.bvar 2) (.const vNameNatZero []))))⟩
  let df1 : VDefEq := ⟨1,
    .lam mT (.lam zT (.lam sT (.lam (.const vNameNat [])
      (VExpr.apps (.const vNameNat.mkRec [.param 0])
        [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)])))),
    .lam mT (.lam zT (.lam sT (.lam (.const vNameNat [])
      (.app (.app (.bvar 1) (.bvar 0))
        (VExpr.apps (.const vNameNat.mkRec [.param 0])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))),
    .forallE mT (.forallE zT (.forallE sT (.forallE (.const vNameNat [])
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))⟩
  have hAll : vNatDecl.allDefEqs = [df0, df1] := vNatDecl_allDefEqs_eq_s.1
  rw [hAll, List.mem_cons, List.mem_singleton] at hm
  rcases hm with rfl | rfl
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl hok => ?_⟩
    rcases us with _ | ⟨uE, _ | _⟩ <;> simp [df0] at hl
    obtain ⟨hBEs, hOkN, hOkZ, hOkS, hOkR⟩ := hOk df0 uE (by rw [hAll]; simp) hok
    obtain ⟨hM, hL0, hR0, _, _⟩ := vNatDecl_syn inBoundWf_le8 hN hNZ hNS hNRec
      ⟨hOkN, hOkZ, hOkS⟩ hBEs hOkR
    have hBEs' : InBound8 (VLevel.eval (fun i => [uE].getD i 0) (.succ (.param 0))) := hBEs
    have hBim : InBound8 (VLevel.eval (fun i => [uE].getD i 0) (.imax (.succ .zero) (.succ
      (.param 0)))) :=
      inBound_imax boundedHierarchy8 (by show 1 ≤ 8; omega) hBEs'
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩,
          hBim, rfl, hM.to_isDefEqB, hL0.to_isDefEqB⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩,
          hBim, rfl, hM.to_isDefEqB, hR0.to_isDefEqB⟩⟩
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl hok => ?_⟩
    rcases us with _ | ⟨uE, _ | _⟩ <;> simp [df1] at hl
    obtain ⟨hBEs, hOkN, hOkZ, hOkS, hOkR⟩ := hOk df1 uE (by rw [hAll]; simp) hok
    obtain ⟨hM, _, _, hL1, hR1⟩ := vNatDecl_syn inBoundWf_le8 hN hNZ hNS hNRec
      ⟨hOkN, hOkZ, hOkS⟩ hBEs hOkR
    have hBEs' : InBound8 (VLevel.eval (fun i => [uE].getD i 0) (.succ (.param 0))) := hBEs
    have hBim : InBound8 (VLevel.eval (fun i => [uE].getD i 0) (.imax (.succ .zero) (.succ
      (.param 0)))) :=
      inBound_imax boundedHierarchy8 (by show 1 ≤ 8; omega) hBEs'
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩,
          hBim, rfl, hM.to_isDefEqB, hL1.to_isDefEqB⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩,
          hBim, rfl, hM.to_isDefEqB, hR1.to_isDefEqB⟩⟩

/-- `DefEqsSynInvB` defeq obligations for 1-field non-recursive struct over `Nat`
(`vStringDeclKw` AND `vByteArrayDeclKw`: `iota`, `structEta`, AND `projRed`)! -/
theorem vNonRecNat1Field_defeqs_synInvB {bud : VBudget} {env : Spec.VEnv}
    {I C : VName} (hINeN : I ≠ vNameNat)
    (hN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩) (hOkN : bud.okConst vNameNat [])
    (hI : env.constants I = some ⟨0, .sort (.succ .zero)⟩)
    (hC : env.constants C = some ⟨0, .forallE (.const vNameNat []) (.const I [])⟩)
    (hR : env.constants I.mkRec =
      some ⟨1, ({ uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
                  types := [{ name := I, indices := []
                              ctors := [{ name := C, fields := [.const vNameNat []],
                                          fieldSorts := [.succ .zero], indices := [] }] }] }
                  : VInductDecl).recTypeExpr 0
        { name := I, indices := []
          ctors := [{ name := C, fields := [.const vNameNat []], fieldSorts := [.succ .zero],
                      indices := [] }] }⟩)
    (hOkI : bud.okConst I []) (hOkC : bud.okConst C [])
    (hOkR1 : bud.okConst I.mkRec [1])
    (hOkIota : ∀ df uE,
      df ∈ ({ uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
              types := [{ name := I, indices := []
                          ctors := [{ name := C, fields := [.const vNameNat []],
                                      fieldSorts := [.succ .zero], indices := [] }] }] }
              : VInductDecl).iotaDefEqs →
      bud.okDefEq df [uE] → InBound8 (uE + 1) ∧ bud.okConst I.mkRec [uE])
    {df : VDefEq}
    (hm : df ∈ ({ uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
                  types := [{ name := I, indices := []
                              ctors := [{ name := C, fields := [.const vNameNat []],
                                          fieldSorts := [.succ .zero], indices := [] }] }] }
                  : VInductDecl).allDefEqs) :
    ((∀ l, df.lhs ≠ .sort l) ∧ (∀ l, df.rhs ≠ .sort l)) ∧
    ((∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B)) ∧
    ((∀ f a, df.lhs ≠ .app f a) ∧ (∀ f a, df.rhs ≠ .app f a)) ∧
    (∀ us, us.length = df.uvars → bud.okDefEq df us →
      ((∀ c ls, df.lhs = .const c ls → ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
          (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls) ∧
       (∀ c ls, df.rhs = .const c ls → ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
          (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls)) ∧
      (let v0 := fun i => us.getD i 0
       (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
          df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
       (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
          df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound8 bud env df.uvars v0 [A] b B))) := by
  let F : VExpr := .const vNameNat []
  let decl : VInductDecl :=
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
      types := [{ name := I, indices := []
                  ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero],
                              indices := [] }] }] }
  let mT : VExpr := .forallE (.const I []) (.sort (.param 0))
  let minT : VExpr := .forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0)))
  let iotaDf : VDefEq :=
    ⟨1, .lam mT (.lam minT (.lam F (.app (.app (.app (.const I.mkRec [.param 0]) (.bvar 2))
          (.bvar 1)) (.app (.const C []) (.bvar 0))))),
        .lam mT (.lam minT (.lam F (.app (.bvar 1) (.bvar 0)))),
        .forallE mT (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0)))))⟩
  let projE (sE : VExpr) : VExpr :=
    .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F)) (.lam F (.bvar 0))) sE
  let etaDf : VDefEq :=
    ⟨0, .lam (.const I []) (.bvar 0),
        .lam (.const I []) (.app (.const C []) (projE (.bvar 0))),
        .forallE (.const I []) (.const I [])⟩
  let projDf : VDefEq :=
    ⟨0, .lam F (projE (.app (.const C []) (.bvar 0))), .lam F (.bvar 0), .forallE F F⟩
  obtain ⟨hRecTyEq, hIotaEq, hAllEq⟩ := vNonRecNat1Field_shapes_s (I := I) (C := C) hINeN
  change df ∈ decl.allDefEqs at hm
  rw [hAllEq, List.mem_cons, List.mem_cons, List.mem_singleton] at hm
  have hB1 : ∀ v0, InBound8 (VLevel.eval v0 (.succ .zero)) := fun _ => by show 1 ≤ 8; omega
  have hNT : ∀ {U v0 Γ}, HasTypeB InBound8 bud env U v0 Γ F (.sort (.succ .zero)) := fun {U v0 Γ} =>
    .constDF hN rfl rfl (by simp) (by simp) .nil hOkN
  have hIT : ∀ {U v0 Γ}, HasTypeB InBound8 bud env U v0 Γ (.const I []) (.sort (.succ .zero)) :=
    fun {U v0 Γ} => .constDF hI rfl rfl (by simp) (by simp) .nil hOkI
  have hCT : ∀ {U v0 Γ}, HasTypeB InBound8 bud env U v0 Γ (.const C []) (.forallE F (.const I
    [])) :=
    fun {U v0 Γ} => .constDF hC rfl rfl (by simp) (by simp) .nil hOkC
  have hProjTy : ∀ {v0 Γ s}, HasTypeB InBound8 bud env 0 v0 Γ s (.const I []) →
      HasTypeB InBound8 bud env 0 v0 Γ (projE s) F := fun {v0 Γ s} hs => by
    have hRC : HasTypeB InBound8 bud env 0 v0 Γ (.const I.mkRec [.succ .zero])
        ((decl.recTypeExpr 0 _).instL [.succ .zero]) :=
      .constDF hR rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF])
        (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval] using hOkR1)
    rw [hRecTyEq] at hRC
    simp only [VExpr.instL, List.map_nil, VLevel.inst, List.getD_cons_zero] at hRC
    have hMot : HasTypeB InBound8 bud env 0 v0 Γ (.lam (.const I []) F)
        (.forallE (.const I []) (.sort (.succ .zero))) := .lamDF (hB1 v0) hIT hNT
    have h1 := IsDefEqB.appDF hRC hMot
    simp [F, VExpr.inst, VExpr.liftN] at h1
    have hMin : HasTypeB InBound8 bud env 0 v0 Γ (.lam F (.bvar 0))
        (.forallE F (.app (.lam (.const I []) F) (.app (.const C []) (.bvar 0)))) := by
      have hbv0 : HasTypeB InBound8 bud env 0 v0 (F :: Γ) (.bvar 0) F := by
        simpa [HasTypeB, F, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
            (Γ := F :: Γ) .zero
      have hCx : HasTypeB InBound8 bud env 0 v0 (F :: Γ) (.app (.const C []) (.bvar 0))
          (.const I []) := by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hCT hbv0
      have hBeta : IsDefEqB InBound8 bud env 0 v0 (F :: Γ)
          (.app (.lam (.const I []) F) (.app (.const C []) (.bvar 0))) F (.sort (.succ .zero)) := by
        simpa [F, VExpr.inst] using IsDefEqB.beta (hB1 v0) hIT hNT hCx
      exact .lamDF (hB1 v0) hNT (.defeq (hB1 v0) (.symm hBeta) hbv0)
    have h2 := IsDefEqB.appDF h1 (by simpa [HasTypeB, F] using hMin)
    simp [VExpr.inst] at h2
    have h3 := IsDefEqB.appDF h2 hs
    simp [VExpr.inst, VExpr.liftN_zero] at h3
    have hBetaS : IsDefEqB InBound8 bud env 0 v0 Γ
        (.app (.lam (.const I []) (.const vNameNat [])) s) F (.sort (.succ .zero)) := by
      simpa [F, VExpr.inst] using IsDefEqB.beta (hB1 v0) hIT hNT hs
    exact .defeq (hB1 v0) hBetaS h3
  rcases hm with rfl | rfl | rfl
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl hok => ?_⟩
    rcases us with _ | ⟨uE, _ | _⟩ <;> simp at hl
    let v0 : Nat → Nat := fun i => ([uE]).getD i 0
    obtain ⟨hBEs, hOkR⟩ := hOkIota iotaDf uE (hIotaEq ▸ List.mem_singleton_self _) hok
    have hBE : InBound8 (VLevel.eval v0 (.param 0)) := by
      show uE ≤ 8; have : uE + 1 ≤ 8 := hBEs; omega
    have hBEs' : InBound8 (VLevel.eval v0 (.succ (.param 0))) := by
      simpa [v0, VLevel.eval] using hBEs
    have hBMot := inBound_imax boundedHierarchy8 (hB1 v0) hBEs'
    have hBMin := inBound_imax boundedHierarchy8 (hB1 v0) hBE
    have hMT : HasTypeB InBound8 bud env 1 v0 [] mT (.sort (.imax (.succ .zero) (.succ
      (.param 0)))) :=
      .forallEDF (hB1 v0) hBEs' hIT (.sortDF Nat.zero_lt_one Nat.zero_lt_one
        (VLevel.equiv_refl _) hBEs')
    have hMinT : HasTypeB InBound8 bud env 1 v0 [mT] minT (.sort (.imax (.succ .zero)
      (.param 0))) := by
      have hm1' : HasTypeB InBound8 bud env 1 v0 [F, mT] (.bvar 1) mT := by
        simpa [HasTypeB, mT, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (Γ := [F, mT]) (.succ .zero)
      have hb0 : HasTypeB InBound8 bud env 1 v0 [F, mT] (.bvar 0) F := by
        simpa [HasTypeB, F, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (Γ := [F, mT]) .zero
      have hCx : HasTypeB InBound8 bud env 1 v0 [F, mT] (.app (.const C []) (.bvar 0)) (.const I
        []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hCT hb0
      exact .forallEDF (hB1 v0) hBE hNT (by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1' hCx)
    have hL : HasTypeB InBound8 bud env 1 v0 [mT]
        (.lam minT (.lam F (.app (.app (.app (.const I.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
          (.app (.const C []) (.bvar 0)))))
        (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0))))) := by
      refine .lamDF hBMin hMinT (.lamDF (hB1 v0) hNT ?_)
      have hRC : HasTypeB InBound8 bud env 1 v0 [F, minT, mT] (.const I.mkRec [.param 0])
          ((decl.recTypeExpr 0 _).instL [.param 0]) :=
        .constDF hR rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF])
          (.cons (VLevel.equiv_refl _) .nil) (by simpa [v0, VLevel.eval] using hOkR)
      rw [hRecTyEq] at hRC
      simp only [mT, minT, F, VExpr.instL, List.map_nil, VLevel.inst, List.getD_cons_zero] at hRC
      have hb2 : HasTypeB InBound8 bud env 1 v0 [F, minT, mT] (.bvar 2) mT := by
        simpa [HasTypeB, mT, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (Γ := [F, minT, mT]) (.succ (.succ .zero))
      have hb1 : HasTypeB InBound8 bud env 1 v0 [F, minT, mT] (.bvar 1)
          (.forallE F (.app (.bvar 3) (.app (.const C []) (.bvar 0)))) := by
        simpa [HasTypeB, minT, F, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (Γ := [F, minT, mT]) (.succ .zero)
      have hb0 : HasTypeB InBound8 bud env 1 v0 [F, minT, mT] (.bvar 0) F := by
        simpa [HasTypeB, F, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (Γ := [F, minT, mT]) .zero
      have hCx : HasTypeB InBound8 bud env 1 v0 [F, minT, mT] (.app (.const C []) (.bvar 0))
          (.const I []) := by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hCT hb0
      have h1 := IsDefEqB.appDF hRC hb2; simp [VExpr.inst, VExpr.liftN] at h1
      have h2 := IsDefEqB.appDF h1 hb1; simp [VExpr.inst] at h2
      simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h2 hCx
    have hR' : HasTypeB InBound8 bud env 1 v0 [mT]
        (.lam minT (.lam F (.app (.bvar 1) (.bvar 0))))
        (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0))))) := by
      refine .lamDF hBMin hMinT (.lamDF (hB1 v0) hNT ?_)
      have hb1 : HasTypeB InBound8 bud env 1 v0 [F, minT, mT] (.bvar 1)
          (.forallE F (.app (.bvar 3) (.app (.const C []) (.bvar 0)))) := by
        simpa [HasTypeB, minT, F, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (Γ := [F, minT, mT]) (.succ .zero)
      have hb0 : HasTypeB InBound8 bud env 1 v0 [F, minT, mT] (.bvar 0) F := by
        simpa [HasTypeB, F, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (Γ := [F, minT, mT]) .zero
      simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hb1 hb0
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hBMot,
          rfl, hMT, hL⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hBMot,
          rfl, hMT, hR'⟩⟩
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl _ => ?_⟩
    have hn := List.eq_nil_of_length_eq_zero hl; subst hn
    have hb0 : HasTypeB InBound8 bud env 0 (fun i => [].getD i 0) [.const I []] (.bvar 0)
        (.const I []) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0)
          (v := fun i => [].getD i 0) (Γ := [.const I []]) .zero
    have hRhs : HasTypeB InBound8 bud env 0 (fun i => [].getD i 0) [.const I []]
        (.app (.const C []) (projE (.bvar 0))) (.const I []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hCT (hProjTy hb0)
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ .zero, _, trivial, hB1 _, rfl, hIT, hb0⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ .zero, _, trivial, hB1 _, rfl, hIT, hRhs⟩⟩
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl _ => ?_⟩
    have hn := List.eq_nil_of_length_eq_zero hl; subst hn
    have hb0 : HasTypeB InBound8 bud env 0 (fun i => [].getD i 0) [F] (.bvar 0) F := by
      simpa [HasTypeB, F, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0)
          (v := fun i => [].getD i 0) (Γ := [F]) .zero
    have hCx : HasTypeB InBound8 bud env 0 (fun i => [].getD i 0) [F]
        (.app (.const C []) (.bvar 0)) (.const I []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hCT hb0
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ .zero, _, trivial, hB1 _, rfl, hNT, hProjTy hCx⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ .zero, _, trivial, hB1 _, rfl, hNT, hb0⟩⟩

/-! ## 4. Unconditional `DefEqsSynInvB InBound8 budKissat10 envKissat10` (ALL 10/10 Decls!) -/

/-- Helper: `const_ty_equiv` for prefix 1–5 constants (`False`..`ByteArray`) in `envKissat10`! -/
private theorem envKissat10_prefix5_const_ty_equiv {c : VName} {ci : VConstant}
  {ls1 ls2 : List VLevel}
    {U : Nat} {v : Nat → Nat} (hP : isKissatPrefix5Const c)
    (hc : envKissat10.constants c = some ci)
    (hl1 : ls1.length = ci.uvars) (hl2 : ls2.length = ci.uvars)
    (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U)
    (hleq : VLevel.ListEquiv ls1 ls2) (hok : budKissat10.okConst c (ls1.map (VLevel.eval v))) :
    ∃ u, InBound8 (u.eval v) ∧
      IsDefEqB InBound8 budKissat10 envKissat10 U v []
        (ci.type.instL ls1) (ci.type.instL ls2) (.sort u) := by
  obtain ⟨hF, hN, hZ, hS, hNRec, hStr, hStrMk, hStrRec, hU64, hBA, hBAMk, hBARec, _⟩ :=
    envKissat10_consts_and_recs_cert
  obtain ⟨hOkN, hOkZ, hOkS, hOkStr, hOkStrMk, _, hOkBA, hOkBAMk, _, _, _, _, _, _,
    hNatOkR, hStrOkR, hBAOkR, _⟩ := envKissat10_budgets_cert
  obtain ⟨hFRec, hOkF, hFOkR⟩ := envKissat10_falseRec_cert
  have hB0 : InBound8 (VLevel.eval v .zero) := by show 0 ≤ 8; omega
  have hB1 : InBound8 (VLevel.eval v (.succ .zero)) := by show 1 ≤ 8; omega
  have hB2 : InBound8 (VLevel.eval v (.succ (.succ .zero))) := by show 2 ≤ 8; omega
  have hBim11 : InBound8 (VLevel.eval v (.imax (.succ .zero) (.succ .zero))) := by show 1 ≤ 8; omega
  have hNT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameNat [])
      (.sort (.succ .zero)) := fun Γ => .constDF hN rfl rfl (by simp) (by simp) .nil hOkN
  have hStrT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameString [])
      (.sort (.succ .zero)) := fun Γ => .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr
  have hBAT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameByteArrayW [])
      (.sort (.succ .zero)) := fun Γ => .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hRec1Equiv : ∀ (I C : VName) (hIC : envKissat10.constants I = some ⟨0, .sort (.succ .zero)⟩)
      (hCC : envKissat10.constants C = some ⟨0, .forallE (.const vNameNat []) (.const I [])⟩)
      (hOkIC : budKissat10.okConst I []) (hOkCC : budKissat10.okConst C []) (u1 u2 : VLevel),
      u1.WF U → u2.WF U → u1.Equiv u2 → u1.eval v ≤ 7 →
      let m1 : VExpr := .forallE (.const I []) (.sort u1)
      let m2 : VExpr := .forallE (.const I []) (.sort u2)
      let minT : VExpr := .forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const C [])
        (.bvar 0)))
      ∃ u, InBound8 (u.eval v) ∧
        IsDefEqB InBound8 budKissat10 envKissat10 U v []
          (.forallE m1 (.forallE minT (.forallE (.const I []) (.app (.bvar 2) (.bvar 0)))))
          (.forallE m2 (.forallE minT (.forallE (.const I []) (.app (.bvar 2) (.bvar 0)))))
          (.sort u) := fun I C hIC hCC hOkIC hOkCC u1 u2 hw1' hw2' heq hu7 => by
    have hBu1 : InBound8 (u1.eval v) := by show u1.eval v ≤ 8; omega
    have hBu1s : InBound8 (VLevel.eval v (.succ u1)) := by show u1.eval v + 1 ≤ 8; omega
    have hBm := inBound_imax boundedHierarchy8 hB1 hBu1s
    have hBmin := inBound_imax boundedHierarchy8 hB1 hBu1
    have hBr := inBound_imax boundedHierarchy8 hBmin hBmin
    refine ⟨_, inBound_imax boundedHierarchy8 hBm hBr, ?_⟩
    have hIC' : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const I [])
        (.sort (.succ .zero)) := fun Γ => .constDF hIC rfl rfl (by simp) (by simp) .nil hOkIC
    have hCC' : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const C [])
        (.forallE (.const vNameNat []) (.const I [])) := fun Γ =>
      .constDF hCC rfl rfl (by simp) (by simp) .nil hOkCC
    have hMEq : IsDefEqB InBound8 budKissat10 envKissat10 U v []
        (.forallE (.const I []) (.sort u1)) (.forallE (.const I []) (.sort u2))
        (.sort (.imax (.succ .zero) (.succ u1))) :=
      .forallEDF hB1 hBu1s (hIC' _) (.sortDF hw1' hw2' heq hBu1s)
    have hMinT : HasTypeB InBound8 budKissat10 envKissat10 U v
        [.forallE (.const I []) (.sort u1)]
        (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
        (.sort (.imax (.succ .zero) u1)) := by
      have hm1' : HasTypeB InBound8 budKissat10 envKissat10 U v
          [.const vNameNat [], .forallE (.const I []) (.sort u1)] (.bvar 1)
          (.forallE (.const I []) (.sort u1)) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := [.const vNameNat [], .forallE (.const I []) (.sort u1)])
            (.succ .zero)
      have hb0 : HasTypeB InBound8 budKissat10 envKissat10 U v
          [.const vNameNat [], .forallE (.const I []) (.sort u1)] (.bvar 0)
            (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := [.const vNameNat [], .forallE (.const I []) (.sort u1)]) .zero
      have hCx : HasTypeB InBound8 budKissat10 envKissat10 U v
          [.const vNameNat [], .forallE (.const I []) (.sort u1)]
          (.app (.const C []) (.bvar 0)) (.const I []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCC' _) hb0
      exact .forallEDF hB1 hBu1 (hNT _) (by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1' hCx)
    have hResT : HasTypeB InBound8 budKissat10 envKissat10 U v
        [.const I [], .forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const C []) (.bvar 0))),
          .forallE (.const I []) (.sort u1)]
        (.app (.bvar 2) (.bvar 0)) (.sort u1) := by
      let Γ3 : List VExpr := [.const I [], .forallE (.const vNameNat []) (.app (.bvar 1) (.app
        (.const C [])
        (.bvar 0))), .forallE (.const I []) (.sort u1)]
      have hm2' : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.bvar 2)
          (.forallE (.const I []) (.sort u1)) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ3) (.succ (.succ .zero))
      have hb0 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.bvar 0) (.const I []) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ3) .zero
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm2' hb0
    exact .forallEDF hBm hBr hMEq (.forallEDF hBmin hBmin hMinT (.forallEDF hB1 hBu1
      (hIC' _) hResT))
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hF] at hc; injection hc with h; subst h
    exact ⟨.succ .zero, hB1, .sortDF trivial trivial (VLevel.equiv_refl _) hB1⟩
  · rw [hFRec] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hu7 : u1.eval v ≤ 7 := (hFOkR (u1.eval v)).mp (by simpa using hok)
    have hBu1 : InBound8 (u1.eval v) := by show u1.eval v ≤ 8; omega
    have hBu1s : InBound8 (VLevel.eval v (.succ u1)) := by show u1.eval v + 1 ≤ 8; omega
    have hBm := inBound_imax boundedHierarchy8 hB0 hBu1s
    have hBr := inBound_imax boundedHierarchy8 hB0 hBu1
    refine ⟨_, inBound_imax boundedHierarchy8 hBm hBr, ?_⟩
    simp only [VExpr.instL, List.map_nil, VLevel.inst, List.getD_cons_zero]
    have hFT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const stdFalseName [])
        (.sort .zero) := fun Γ => .constDF hF rfl rfl (by simp) (by simp) .nil hOkF
    have hMEq := IsDefEqB.forallEDF hB0 hBu1s (hFT [])
      (.sortDF (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq hBu1s)
    have hRes : HasTypeB InBound8 budKissat10 envKissat10 U v
        [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort u1)]
        (.app (.bvar 1) (.bvar 0)) (.sort u1) := by
      have hm1' : HasTypeB InBound8 budKissat10 envKissat10 U v
          [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort u1)] (.bvar 1)
          (.forallE (.const stdFalseName []) (.sort u1)) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := [.const stdFalseName [], .forallE (.const stdFalseName [])
              (.sort u1)]) (.succ .zero)
      have hb0 : HasTypeB InBound8 budKissat10 envKissat10 U v
          [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort u1)] (.bvar 0)
          (.const stdFalseName []) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := [.const stdFalseName [], .forallE (.const stdFalseName [])
              (.sort u1)]) .zero
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1' hb0
    exact .forallEDF hBm hBr hMEq (.forallEDF hB0 hBu1 (hFT _) hRes)
  · rw [hN] at hc; injection hc with h; subst h
    exact ⟨.succ (.succ .zero), hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB2⟩
  · rw [hZ] at hc; injection hc with h; subst h
    exact ⟨.succ .zero, hB1, hNT []⟩
  · rw [hS] at hc; injection hc with h; subst h
    exact ⟨_, hBim11, .forallEDF hB1 hB1 (hNT _) (hNT _)⟩
  · rw [hNRec] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hu7 : u1.eval v ≤ 7 := (hNatOkR (u1.eval v)).mp (by simpa using hok)
    rw [vNatDecl_allDefEqs_eq_s.2]
    simp only [VExpr.instL, List.map_nil, VLevel.inst, List.getD_cons_zero]
    have hBu1 : InBound8 (u1.eval v) := by show u1.eval v ≤ 8; omega
    have hBu1s : InBound8 (VLevel.eval v (.succ u1)) := by show u1.eval v + 1 ≤ 8; omega
    have hBm := inBound_imax boundedHierarchy8 hB1 hBu1s
    have hBs1 := inBound_imax boundedHierarchy8 hBu1 hBu1
    have hBs := inBound_imax boundedHierarchy8 hB1 hBs1
    have hBnu := inBound_imax boundedHierarchy8 hB1 hBu1
    have hBsr := inBound_imax boundedHierarchy8 hBs hBnu
    have hBzsr := inBound_imax boundedHierarchy8 hBu1 hBsr
    refine ⟨_, inBound_imax boundedHierarchy8 hBm hBzsr, ?_⟩
    have hZT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameNatZero [])
        (.const vNameNat []) := fun Γ => .constDF hZ rfl rfl (by simp) (by simp) .nil hOkZ
    have hST : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) := fun Γ =>
      .constDF hS rfl rfl (by simp) (by simp) .nil hOkS
    let m1 : VExpr := .forallE (.const vNameNat []) (.sort u1)
    let zT : VExpr := .app (.bvar 0) (.const vNameNatZero [])
    let sT : VExpr := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
    have hMEq := IsDefEqB.forallEDF hB1 hBu1s (hNT [])
      (.sortDF (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq hBu1s)
    have hZTy : HasTypeB InBound8 budKissat10 envKissat10 U v [m1] zT (.sort u1) := by
      have hm0 : HasTypeB InBound8 budKissat10 envKissat10 U v [m1] (.bvar 0) m1 := by
        simpa [HasTypeB, m1, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := [m1]) .zero
      simpa [HasTypeB, zT, VExpr.inst] using IsDefEqB.appDF hm0 (hZT _)
    have hSTy : HasTypeB InBound8 budKissat10 envKissat10 U v [zT, m1] sT
        (.sort (.imax (.succ .zero) (.imax u1 u1))) := by
      let Γ3 := [.const vNameNat [], zT, m1]
      have hm2 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.bvar 2) m1 := by
        simpa [HasTypeB, m1, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ3) (.succ (.succ .zero))
      have hn0 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.bvar 0)
        (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ3) .zero
      have hMn : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.app (.bvar 2) (.bvar 0))
          (.sort u1) := by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm2 hn0
      let Γ4 := .app (.bvar 2) (.bvar 0) :: Γ3
      have hm3 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 3) m1 := by
        simpa [HasTypeB, m1, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
      have hn1 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 1)
        (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ4) (.succ .zero)
      have hSn : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4
          (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hST _) hn1
      have hMSn : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort u1) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm3 hSn
      exact .forallEDF hB1 hBs1 (hNT _) (.forallEDF hBu1 hBu1 hMn hMSn)
    have hRes : HasTypeB InBound8 budKissat10 envKissat10 U v
        [.const vNameNat [], sT, zT, m1] (.app (.bvar 3) (.bvar 0)) (.sort u1) := by
      let Γ4 := [.const vNameNat [], sT, zT, m1]
      have hm3 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 3) m1 := by
        simpa [HasTypeB, m1, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
      have hb0 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 0)
        (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ4) .zero
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm3 hb0
    exact .forallEDF hBm hBzsr hMEq (.forallEDF hBu1 hBsr hZTy
      (.forallEDF hBs hBnu hSTy (.forallEDF hB1 hBu1 (hNT _) hRes)))
  · rw [hStr] at hc; injection hc with h; subst h
    exact ⟨.succ (.succ .zero), hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB2⟩
  · rw [hStrMk] at hc; injection hc with h; subst h
    exact ⟨_, hBim11, .forallEDF hB1 hB1 (hNT _) (hStrT _)⟩
  · rw [hStrRec] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hu7 : u1.eval v ≤ 7 := (hStrOkR (u1.eval v)).mp (by simpa using hok)
    have hEqRec : vStringDeclKw.recTypeExpr 0 (vStringDeclKw.types[0]'(by decide)) =
        .forallE (.forallE (.const vNameString []) (.sort (.param 0)))
          (.forallE (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const vNameStringMkW [])
            (.bvar 0)))) (.forallE (.const vNameString []) (.app (.bvar 2) (.bvar 0)))) :=
      (vNonRecNat1Field_shapes_s (I := vNameString) (C := vNameStringMkW)
        (vName_ne_of_root_s (ra := "String") (rb := "Nat") rfl rfl (by decide))).1
    rw [hEqRec]
    simp only [VExpr.instL, List.map_nil, VLevel.inst, List.getD_cons_zero]
    exact hRec1Equiv vNameString vNameStringMkW hStr hStrMk hOkStr hOkStrMk u1 u2
      (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq hu7
  · rw [hU64] at hc; injection hc with h; subst h
    exact ⟨.succ (.succ .zero), hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB2⟩
  · rw [hBA] at hc; injection hc with h; subst h
    exact ⟨.succ (.succ .zero), hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB2⟩
  · rw [hBAMk] at hc; injection hc with h; subst h
    exact ⟨_, hBim11, .forallEDF hB1 hB1 (hNT _) (hBAT _)⟩
  · rw [hBARec] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hu7 : u1.eval v ≤ 7 := (hBAOkR (u1.eval v)).mp (by simpa using hok)
    have hEqRec : vByteArrayDeclKw.recTypeExpr 0 (vByteArrayDeclKw.types[0]'(by decide)) =
        .forallE (.forallE (.const vNameByteArrayW []) (.sort (.param 0)))
          (.forallE (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const vNameByteArrayMkW
            [])
            (.bvar 0)))) (.forallE (.const vNameByteArrayW []) (.app (.bvar 2) (.bvar 0)))) :=
      (vNonRecNat1Field_shapes_s (I := vNameByteArrayW) (C := vNameByteArrayMkW)
        (vName_ne_of_root_s (ra := "ByteArray") (rb := "Nat") rfl rfl (by decide))).1
    rw [hEqRec]
    simp only [VExpr.instL, List.map_nil, VLevel.inst, List.getD_cons_zero]
    exact hRec1Equiv vNameByteArrayW vNameByteArrayMkW hBA hBAMk hOkBA hOkBAMk u1 u2
      (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq hu7

/-- Helper: `const_ty_equiv` for tail 6–10 constants (`Eq`..`kissat_unsat_ok`) in `envKissat10`! -/
private theorem envKissat10_tail5_const_ty_equiv {c : VName} {ci : VConstant}
  {ls1 ls2 : List VLevel}
    {U : Nat} {v : Nat → Nat} (hT : isKissatTail5Const c)
    (hc : envKissat10.constants c = some ci)
    (hl1 : ls1.length = ci.uvars) (hl2 : ls2.length = ci.uvars)
    (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U)
    (hleq : VLevel.ListEquiv ls1 ls2) (hok : budKissat10.okConst c (ls1.map (VLevel.eval v))) :
    ∃ u, InBound8 (u.eval v) ∧
      IsDefEqB InBound8 budKissat10 envKissat10 U v []
        (ci.type.instL ls1) (ci.type.instL ls2) (.sort u) := by
  obtain ⟨_, _, hZ, hS, _, hStr, hStrMk, _, hU64, hBA, hBAMk, _,
    hEq, hEqR, hEqRec, hWp, hWpC, hWpRec, hEv, hBv, hOk⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨_, hOkZ, hOkS, hOkStr, hOkStrMk, hOkU64, hOkBA, hOkBAMk, hOkWp, hOkWpC, hOkEv, _,
    hU64Df, hOkU64Df, _, _, _, hEqOk, hEqROk, hEqOkR, hWpOkR⟩ := envKissat10_budgets_cert
  have hB0 : InBound8 (VLevel.eval v .zero) := by show 0 ≤ 8; omega
  have hB1 : InBound8 (VLevel.eval v (.succ .zero)) := by show 1 ≤ 8; omega
  have hStrT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameString [])
      (.sort (.succ .zero)) := fun Γ => .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr
  have hBAT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameByteArrayW [])
      (.sort (.succ .zero)) := fun Γ => .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hU64T : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameUInt64W [])
      (.sort (.succ .zero)) := fun Γ => .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64
  have hSymT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eSymK (.const vNameString []) :=
    fun Γ => by
      simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hOkStrMk)
          (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatSymNat)
  have hB0T : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eB0K (.const vNameByteArrayW
    []) :=
    fun Γ => by
      simpa [HasTypeB, eB0K, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk)
          (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatUnsatProgNat)
  have hB1T : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eB1K (.const vNameByteArrayW
    []) :=
    fun Γ => by
      simpa [HasTypeB, eB1K, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk)
          (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatFuelNat)
  have hWorkT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eWorkK (.const vNameUInt64W
    []) :=
    fun Γ => by
      have hU64Eq : IsDefEqB InBound8 budKissat10 envKissat10 U v Γ
          (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ) (ls := []) hU64Df rfl (by simp) hOkU64Df
      exact .defeq hB1 (.symm hU64Eq) (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatWorkCap)
  have hWpR' : envKissat10.constants nativeBinWpCfgK.indNm.mkRec =
        some ⟨1, nativeBinWpCfgK.recTy⟩ := by
      have hRecEq : vNativeBinWpDeclK.recTypeExpr 0
          (vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl])) =
          nativeBinWpCfgK.recTy := by
        have hL0 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty0.2
        have hL1 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty1.2
        have hL2 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty2.2
        have hL3 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty3.2
        have hLe0 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e0.2
        have hLe1 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e1.2
        have hLe2 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e2.2
        have hLe3 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e3.2
        have hI0 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty0.1
        have hI1 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty1.1
        have hI2 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty2.1
        have hI3 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty3.1
        have hIe0 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e0.1
        have hIe1 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e1.1
        have hIe2 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e2.1
        have hIe3 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e3.1
        simp [← nativeBinWpCfgK_decl_eq, PropK4Cfg.decl, VInductDecl.recTypeExpr,
          VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
          VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
          VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.foralls,
          VExpr.apps, VExpr.bvars, VLevel.params, VExpr.liftN, hL0, hL1, hL2, hL3, hLe0, hLe1,
          hLe2, hLe3, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3,
          PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4]
      exact hRecEq ▸ hWpRec
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vEqDecl_const_ty_equiv boundedHierarchy8 budKissat10 envKissat10 U v
      hEq hEqR hEqRec
      (fun u h => by have hu := (hEqOk u).mp h; show u + 1 ≤ 8; omega)
      (fun u h => by have hu := (hEqROk u).mp h; exact ⟨by show u + 1 ≤ 8; omega, (hEqOk u).mpr hu⟩)
      (fun uE u h => by
        obtain ⟨hu, huE⟩ := (hEqOkR uE u).mp h
        exact ⟨by show uE + 1 ≤ 8; omega, by show u + 1 ≤ 8; omega,
          (hEqOk u).mpr hu, (hEqROk u).mpr hu⟩)
      (Or.inl rfl) hc hl1 hl2 hw1 hw2 hleq hok
  · exact vEqDecl_const_ty_equiv boundedHierarchy8 budKissat10 envKissat10 U v
      hEq hEqR hEqRec
      (fun u h => by have hu := (hEqOk u).mp h; show u + 1 ≤ 8; omega)
      (fun u h => by have hu := (hEqROk u).mp h; exact ⟨by show u + 1 ≤ 8; omega, (hEqOk u).mpr hu⟩)
      (fun uE u h => by
        obtain ⟨hu, huE⟩ := (hEqOkR uE u).mp h
        exact ⟨by show uE + 1 ≤ 8; omega, by show u + 1 ≤ 8; omega,
          (hEqOk u).mpr hu, (hEqROk u).mpr hu⟩)
      (Or.inr (Or.inl rfl)) hc hl1 hl2 hw1 hw2 hleq hok
  · exact vEqDecl_const_ty_equiv boundedHierarchy8 budKissat10 envKissat10 U v
      hEq hEqR hEqRec
      (fun u h => by have hu := (hEqOk u).mp h; show u + 1 ≤ 8; omega)
      (fun u h => by have hu := (hEqROk u).mp h; exact ⟨by show u + 1 ≤ 8; omega, (hEqOk u).mpr hu⟩)
      (fun uE u h => by
        obtain ⟨hu, huE⟩ := (hEqOkR uE u).mp h
        exact ⟨by show uE + 1 ≤ 8; omega, by show u + 1 ≤ 8; omega,
          (hEqOk u).mpr hu, (hEqROk u).mpr hu⟩)
      (Or.inr (Or.inr rfl)) hc hl1 hl2 hw1 hw2 hleq hok
  · exact vPropK4Decl_const_ty_equiv boundedHierarchy8 budKissat10 envKissat10 U v
      nativeBinWpCfgK_wf hWp hWpC hWpR' hOkWp hOkWpC
      (fun uE h => by have hu := (hWpOkR uE).mp h; show uE + 1 ≤ 8; omega)
      hStrT hBAT hBAT hU64T hSymT hB0T hB1T hWorkT (Or.inl rfl) hc hl1 hl2 hw1 hw2 hleq hok
  · exact vPropK4Decl_const_ty_equiv boundedHierarchy8 budKissat10 envKissat10 U v
      nativeBinWpCfgK_wf hWp hWpC hWpR' hOkWp hOkWpC
      (fun uE h => by have hu := (hWpOkR uE).mp h; show uE + 1 ≤ 8; omega)
      hStrT hBAT hBAT hU64T hSymT hB0T hB1T hWorkT (Or.inr (Or.inl rfl)) hc hl1 hl2 hw1 hw2 hleq hok
  · exact vPropK4Decl_const_ty_equiv boundedHierarchy8 budKissat10 envKissat10 U v
      nativeBinWpCfgK_wf hWp hWpC hWpR' hOkWp hOkWpC
      (fun uE h => by have hu := (hWpOkR uE).mp h; show uE + 1 ≤ 8; omega)
      hStrT hBAT hBAT hU64T hSymT hB0T hB1T hWorkT (Or.inr (Or.inr rfl)) hc hl1 hl2 hw1 hw2 hleq hok
  · rw [hEv] at hc; injection hc with h; subst h
    have hn1 := List.eq_nil_of_length_eq_zero hl1; have hn2 := List.eq_nil_of_length_eq_zero hl2
    subst hn1; subst hn2
    have hBim01 := inBound_imax boundedHierarchy8 hB0 hB1
    have hBim101 := inBound_imax boundedHierarchy8 hB1 hBim01
    have hBim201 := inBound_imax boundedHierarchy8 hB1 hBim101
    have hBim301 := inBound_imax boundedHierarchy8 hB1 hBim201
    refine ⟨_, inBound_imax boundedHierarchy8 hB1 hBim301, ?_⟩
    simp only [vEvalNativeBinRcTy, VExpr.instL, List.map_nil]
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArrayW [],
      .const vNameByteArrayW [], .const vNameString []]
    have hC : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.const vNameNativeBinWpW [])
        nativeBinWpCfgK.indTy := .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
    have b3 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 3) (.const vNameString
      []) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10)
        (env := envKissat10) (U := U) (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
    have b2 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 2) (.const vNameByteArrayW
      []) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10)
        (env := envKissat10) (U := U) (v := v) (Γ := Γ4) (.succ (.succ .zero))
    have b1 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 1) (.const vNameByteArrayW
      []) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10)
        (env := envKissat10) (U := U) (v := v) (Γ := Γ4) (.succ .zero)
    have b0 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4 (.bvar 0) (.const vNameUInt64W
      []) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10)
        (env := envKissat10) (U := U) (v := v) (Γ := Γ4) .zero
    have hWp4 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ4
        (.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0))
        (.sort .zero) := by
      have h1 := IsDefEqB.appDF hC b3; simp only [VExpr.inst] at h1
      have h2 := IsDefEqB.appDF h1 b2; simp only [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 b1; simp only [VExpr.inst] at h3
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h3 b0
    exact .forallEDF hB1 hBim301 (hStrT _) (.forallEDF hB1 hBim201
      (hBAT _) (.forallEDF hB1 hBim101 (hBAT _) (.forallEDF hB1 hBim01 (hU64T _)
        (.forallEDF hB0 hB1 hWp4 (hU64T _)))))
  · rw [hBv] at hc; injection hc with h; subst h
    have hn1 := List.eq_nil_of_length_eq_zero hl1; have hn2 := List.eq_nil_of_length_eq_zero hl2
    subst hn1; subst hn2
    have hBim01 := inBound_imax boundedHierarchy8 hB0 hB1
    have hBim101 := inBound_imax boundedHierarchy8 hB1 hBim01
    have hBim201 := inBound_imax boundedHierarchy8 hB1 hBim101
    refine ⟨_, inBound_imax boundedHierarchy8 hB1 hBim201, ?_⟩
    have hIe : eSymK.instL [] = eSymK := vExpr_instL_wf00 nativeBinWpCfgK_wf.e0.1 []
    simp only [vBvSolveRcTy, VExpr.instL, List.map_nil, hIe]
    let Γ3 : List VExpr := [.const vNameUInt64W [], .const vNameByteArrayW [],
      .const vNameByteArrayW []]
    have hC : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.const vNameNativeBinWpW [])
        nativeBinWpCfgK.indTy := .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
    have b2 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.bvar 2) (.const vNameByteArrayW
      []) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10)
        (env := envKissat10) (U := U) (v := v) (Γ := Γ3) (.succ (.succ .zero))
    have b1 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.bvar 1) (.const vNameByteArrayW
      []) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10)
        (env := envKissat10) (U := U) (v := v) (Γ := Γ3) (.succ .zero)
    have b0 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3 (.bvar 0) (.const vNameUInt64W
      []) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10)
        (env := envKissat10) (U := U) (v := v) (Γ := Γ3) .zero
    have hWp3 : HasTypeB InBound8 budKissat10 envKissat10 U v Γ3
        (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2)) (.bvar 1))
          (.bvar 0))
        (.sort .zero) := by
      have h1 := IsDefEqB.appDF hC (hSymT _); simp only [VExpr.inst] at h1
      have h2 := IsDefEqB.appDF h1 b2; simp only [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 b1; simp only [VExpr.inst] at h3
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h3 b0
    exact .forallEDF hB1 hBim201 (hBAT _) (.forallEDF hB1 hBim101 (hBAT _)
      (.forallEDF hB1 hBim01 (hU64T _) (.forallEDF hB0 hB1 hWp3 (hU64T _))))
  · rw [hOk] at hc; injection hc with h; subst h
    have hn1 := List.eq_nil_of_length_eq_zero hl1; have hn2 := List.eq_nil_of_length_eq_zero hl2
    subst hn1; subst hn2
    have hclOk := (envKissat10_wf8_cert.closed.1 _ _ hOk).1
    have hIOk : (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20).instL [] =
        vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20 := vExpr_instL_wf00 hclOk []
    rw [hIOk]
    refine ⟨.zero, hB0, ?_⟩
    have hEqC : HasTypeB InBound8 budKissat10 envKissat10 U v [] (.const vNameEq [.succ .zero])
        (vEqType.instL [.succ .zero]) :=
      .constDF hEq rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF])
        (.cons (VLevel.equiv_refl _) .nil)
        (by simpa [VLevel.eval] using (hEqOk 1).mpr (by omega))
    simp only [vEqType, VExpr.instL, VLevel.inst, List.getD_cons_zero] at hEqC
    have hEvC : HasTypeB InBound8 budKissat10 envKissat10 U v [] (.const vNameEvalNativeBinRcW [])
        vEvalNativeBinRcTy := .constDF hEv rfl rfl (by simp) (by simp) .nil hOkEv
    have hIe0 : eSymK.instL [] = eSymK := vExpr_instL_wf00 nativeBinWpCfgK_wf.e0.1 []
    have hIe1 : eB0K.instL [] = eB0K := vExpr_instL_wf00 nativeBinWpCfgK_wf.e1.1 []
    have hIe2 : eB1K.instL [] = eB1K := vExpr_instL_wf00 nativeBinWpCfgK_wf.e2.1 []
    have hIe3 : eWorkK.instL [] = eWorkK := vExpr_instL_wf00 nativeBinWpCfgK_wf.e3.1 []
    have hLe0 : ∀ n k, eSymK.liftN n k = eSymK := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e0.2
    have hLe1 : ∀ n k, eB0K.liftN n k = eB0K := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e1.2
    have hLe2 : ∀ n k, eB1K.liftN n k = eB1K := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e2.2
    have hLe3 : ∀ n k, eWorkK.liftN n k = eWorkK := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e3.2
    have hIne0 : ∀ a k, eSymK.inst a k = eSymK := vExpr_inst_wf00 nativeBinWpCfgK_wf.e0.2
    have hIne1 : ∀ a k, eB0K.inst a k = eB0K := vExpr_inst_wf00 nativeBinWpCfgK_wf.e1.2
    have hIne2 : ∀ a k, eB1K.inst a k = eB1K := vExpr_inst_wf00 nativeBinWpCfgK_wf.e2.2
    have hWpC' : envKissat10.constants vNameNativeBinWpCtorW = some ⟨0,
        .app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K) eWorkK⟩ := hWpC
    have hWpCT : HasTypeB InBound8 budKissat10 envKissat10 U v [] (.const vNameNativeBinWpCtorW [])
        (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K) eWorkK) := by
      have h0 := IsDefEqB.constDF (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
        (U := U) (v := v) (Γ := []) hWpC' rfl rfl (by simp) (by simp) .nil hOkWpC
      simpa only [HasTypeB, VExpr.instL, List.map_nil, hIe0, hIe1, hIe2, hIe3] using h0
    have hCall : HasTypeB InBound8 budKissat10 envKissat10 U v []
        (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) eB0K) eB1K) eWorkK)
          (.const vNameNativeBinWpCtorW [])) (.const vNameUInt64W []) := by
      have h1 := IsDefEqB.appDF hEvC (hSymT [])
      simp only [VExpr.inst, show (0 + 1 + 1 + 1 : Nat) = 3 from rfl,
        show (0 + 1 + 1 : Nat) = 2 from rfl, show (0 + 1 : Nat) = 1 from rfl, ↓reduceIte,
        show ¬(3 < 3) from by decide, show (2 < 3) from by decide, show (1 < 3) from by decide,
        show (0 < 3) from by decide, hLe0] at h1
      have h2 := IsDefEqB.appDF h1 (hB0T [])
      simp only [VExpr.inst, show (0 + 1 + 1 : Nat) = 2 from rfl,
        show (0 + 1 : Nat) = 1 from rfl, ↓reduceIte,
        show ¬(2 < 2) from by decide, show (1 < 2) from by decide, show (0 < 2) from by decide,
        hLe1, hIne0] at h2
      have h3 := IsDefEqB.appDF h2 (hB1T [])
      simp only [VExpr.inst, show (0 + 1 : Nat) = 1 from rfl, ↓reduceIte,
        show ¬(1 < 1) from by decide, show (0 < 1) from by decide, hLe2, hIne0, hIne1] at h3
      have h4 := IsDefEqB.appDF h3 (hWorkT [])
      simp only [VExpr.inst, ↓reduceIte, show ¬(0 < 0) from by decide,
        hLe3, hIne0, hIne1, hIne2] at h4
      simpa only [HasTypeB, VExpr.inst] using IsDefEqB.appDF h4 hWpCT
    have h20 : HasTypeB InBound8 budKissat10 envKissat10 U v [] (trNatLit 20)
        (.const vNameUInt64W []) := by
      have hU64Eq : IsDefEqB InBound8 budKissat10 envKissat10 U v []
          (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := []) (ls := []) hU64Df rfl (by simp) hOkU64Df
      exact .defeq hB1 (.symm hU64Eq) (trNatLit_hasTypeB hZ hS hOkZ hOkS 20)
    have ha1 := IsDefEqB.appDF hEqC (hU64T _); simp only [VExpr.inst, VExpr.liftN] at ha1
    have ha2 := IsDefEqB.appDF ha1 hCall; simp only [VExpr.inst] at ha2
    simpa [HasTypeB, vKissatUnsatOkTy, VExpr.inst] using IsDefEqB.appDF ha2 h20

/-- **Unconditional `DefEqsSynInvB InBound8 budKissat10 envKissat10` (`0` hypotheses!)** covering
ALL 10/10 declarations of `bs_kissat`! -/
theorem defEqsSynInvB_kissat10 : DefEqsSynInvB InBound8 budKissat10 envKissat10 := by
  obtain ⟨_, hN, hZ, hS, hNRec, hStr, hStrMk, hStrRec, hU64, hBA, hBAMk, hBARec,
    hEq, hEqR, hEqRec, hWp, hWpC, hWpRec, hEv, hBv, _⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hOkN, hOkZ, hOkS, hOkStr, hOkStrMk, hOkU64, hOkBA, hOkBAMk, hOkWp, hOkWpC, hOkEv, hOkBv,
    hU64Df, hOkU64Df, hNatOkR, hStrOkR, hBAOkR, hEqOk, hEqROk, hEqOkR, hWpOkR⟩ :=
    envKissat10_budgets_cert
  have hB0 : ∀ v0, InBound8 (VLevel.eval v0 .zero) := fun _ => by show 0 ≤ 8; omega
  have hB1 : ∀ v0, InBound8 (VLevel.eval v0 (.succ .zero)) := fun _ => by show 1 ≤ 8; omega
  have hStrT : ∀ {U v0 Γ}, HasTypeB InBound8 budKissat10 envKissat10 U v0 Γ
      (.const vNameString []) (.sort (.succ .zero)) :=
    fun {U v0 Γ} => .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr
  have hBAT : ∀ {U v0 Γ}, HasTypeB InBound8 budKissat10 envKissat10 U v0 Γ
      (.const vNameByteArrayW []) (.sort (.succ .zero)) :=
    fun {U v0 Γ} => .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hU64T : ∀ {U v0 Γ}, HasTypeB InBound8 budKissat10 envKissat10 U v0 Γ
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun {U v0 Γ} => .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64
  have hSymT : ∀ {U v0 Γ}, HasTypeB InBound8 budKissat10 envKissat10 U v0 Γ eSymK
      (.const vNameString []) := fun {U v0 Γ} => by
    simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hOkStrMk)
        (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatSymNat)
  have hB0T : ∀ {U v0 Γ}, HasTypeB InBound8 budKissat10 envKissat10 U v0 Γ eB0K
      (.const vNameByteArrayW []) := fun {U v0 Γ} => by
    simpa [HasTypeB, eB0K, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk)
        (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatUnsatProgNat)
  have hB1T : ∀ {U v0 Γ}, HasTypeB InBound8 budKissat10 envKissat10 U v0 Γ eB1K
      (.const vNameByteArrayW []) := fun {U v0 Γ} => by
    simpa [HasTypeB, eB1K, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk)
        (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatFuelNat)
  have hWorkT : ∀ {U v0 Γ}, HasTypeB InBound8 budKissat10 envKissat10 U v0 Γ eWorkK
      (.const vNameUInt64W []) := fun {U v0 Γ} => by
    have hU64Eq : IsDefEqB InBound8 budKissat10 envKissat10 U v0 Γ
        (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
          (U := U) (v := v0) (Γ := Γ) (ls := []) hU64Df rfl (by simp) hOkU64Df
    exact .defeq (hB1 v0) (.symm hU64Eq) (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatWorkCap)
  have hAllDf : ∀ df, envKissat10.defeqs df →
      ((∀ l, df.lhs ≠ .sort l) ∧ (∀ l, df.rhs ≠ .sort l)) ∧
      ((∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B)) ∧
      ((∀ f a, df.lhs ≠ .app f a) ∧ (∀ f a, df.rhs ≠ .app f a)) ∧
      (∀ us, us.length = df.uvars → budKissat10.okDefEq df us →
        ((∀ c ls, df.lhs = .const c ls → ∃ ci, envKissat10.constants c = some ci ∧
            ls.length = ci.uvars ∧ (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls) ∧
         (∀ c ls, df.rhs = .const c ls → ∃ ci, envKissat10.constants c = some ci ∧
            ls.length = ci.uvars ∧ (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls)) ∧
        (let v0 := fun i => us.getD i 0
         (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
            df.type = .forallE A B ∧ HasTypeB InBound8 budKissat10 envKissat10 df.uvars v0 [] A
              (.sort u) ∧
            HasTypeB InBound8 budKissat10 envKissat10 df.uvars v0 [A] b B) ∧
         (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
            df.type = .forallE A B ∧ HasTypeB InBound8 budKissat10 envKissat10 df.uvars v0 [] A
              (.sort u) ∧
            HasTypeB InBound8 budKissat10 envKissat10 df.uvars v0 [A] b B))) := by
    intro df hd
    rcases envKissat10_defeqs_cases hd with rfl | rfl | hm | hm | hm | rfl | hm | hm
    · -- Step 9: `vBvSolveRcDfK`
      refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl _ => ?_⟩
      have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
      have hIe : eSymK.instL [] = eSymK := vExpr_instL_wf00 nativeBinWpCfgK_wf.e0.1 []
      have hWp3Ty : HasTypeB InBound8 budKissat10 envKissat10 0 v0
          [.const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW []]
          (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2)) (.bvar 1))
            (.bvar 0))
          (.sort .zero) := by
        let Γ3 : List VExpr := [.const vNameUInt64W [], .const vNameByteArrayW [],
          .const vNameByteArrayW []]
        have hC : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ3 (.const vNameNativeBinWpW [])
            nativeBinWpCfgK.indTy := .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
        have b2 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ3 (.bvar 2)
          (.const vNameByteArrayW []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ3) (.succ (.succ .zero))
        have b1 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ3 (.bvar 1)
          (.const vNameByteArrayW []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ3) (.succ .zero)
        have b0 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ3 (.bvar 0) (.const vNameUInt64W
          []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ3) .zero
        have h1 := IsDefEqB.appDF hC hSymT; simp only [VExpr.inst] at h1
        have h2 := IsDefEqB.appDF h1 b2; simp only [VExpr.inst] at h2
        have h3 := IsDefEqB.appDF h2 b1; simp only [VExpr.inst] at h3
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h3 b0
      have hBody : HasTypeB InBound8 budKissat10 envKissat10 0 v0
          [.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2)) (.bvar 1))
            (.bvar 0),
           .const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW []]
          (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) (.bvar 3))
            (.bvar 2))
            (.bvar 1)) (.bvar 0)) (.const vNameUInt64W []) := by
        let Γ4 : List VExpr := [.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK)
          (.bvar 2)) (.bvar 1))
          (.bvar 0), .const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW []]
        have hFC : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.const vNameEvalNativeBinRcW
          [])
            vEvalNativeBinRcTy := .constDF hEv rfl rfl (by simp) (by simp) .nil hOkEv
        have b3 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 3)
          (.const vNameByteArrayW []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ4) (.succ (.succ (.succ .zero)))
        have b2 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 2)
          (.const vNameByteArrayW []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ4) (.succ (.succ .zero))
        have b1 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 1) (.const vNameUInt64W
          []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ4) (.succ .zero)
        have hLe0 : ∀ n k, eSymK.liftN n k = eSymK := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e0.2
        have hIne0 : ∀ a k, eSymK.inst a k = eSymK := vExpr_inst_wf00 nativeBinWpCfgK_wf.e0.2
        have b0 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 0)
            (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 3)) (.bvar 2))
              (.bvar 1)) := by
          simpa only [HasTypeB, VExpr.liftN, Nat.zero_le, ↓reduceIte, hLe0] using
            IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
              (U := 0) (v := v0) (Γ := Γ4) .zero
        have h1 := IsDefEqB.appDF hFC hSymT
        simp only [VExpr.inst, show (0 + 1 + 1 + 1 : Nat) = 3 from rfl,
          show (0 + 1 + 1 : Nat) = 2 from rfl, show (0 + 1 : Nat) = 1 from rfl, ↓reduceIte,
          show ¬(3 < 3) from by decide, show (2 < 3) from by decide, show (1 < 3) from by decide,
          show (0 < 3) from by decide, hLe0] at h1
        have h2 := IsDefEqB.appDF h1 b3
        simp only [VExpr.inst, VExpr.liftN, show (0 + 1 + 1 : Nat) = 2 from rfl,
          show (0 + 1 : Nat) = 1 from rfl, ↓reduceIte,
          show ¬(2 < 2) from by decide, show (1 < 2) from by decide, show (0 < 2) from by decide,
          show (0 : Nat) ≤ 3 from by decide, hIne0] at h2
        have h3 := IsDefEqB.appDF h2 b2
        simp only [VExpr.inst, VExpr.liftN, show (0 + 1 : Nat) = 1 from rfl, ↓reduceIte,
          show ¬(1 < 1) from by decide, show (0 < 1) from by decide,
          show (0 : Nat) ≤ 2 from by decide, hIne0] at h3
        have h4 := IsDefEqB.appDF h3 b1
        simp only [VExpr.inst, VExpr.liftN, ↓reduceIte,
          show ¬(0 < 0) from by decide, show (0 : Nat) ≤ 1 from by decide, hIne0] at h4
        simpa only [HasTypeB, VExpr.inst] using IsDefEqB.appDF h4 b0
      refine ⟨⟨fun c ls h => by
            injection h with h1 h2; subst h1; subst h2
            exact ⟨_, hBv, rfl, by simp, by simp [vBvSolveRcDfK, vBvSolveRcTy, VExpr.instL, hIe]⟩,
          (fun _ _ h => nomatch h)⟩,
        (fun _ _ h => nomatch h), fun A b h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨.succ .zero, _, trivial, hB1 v0, rfl, hBAT,
            .lamDF (hB1 v0) hBAT (.lamDF (hB1 v0) hU64T (.lamDF (hB0 v0) hWp3Ty hBody))⟩⟩
    · -- Step 8: `vEvalNativeBinRcDfK`
      refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl _ => ?_⟩
      have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
      have hWp4Ty : HasTypeB InBound8 budKissat10 envKissat10 0 v0
          [.const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW [],
            .const vNameString []]
          (.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2)) (.bvar 1))
            (.bvar 0))
          (.sort .zero) := by
        let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArrayW [],
          .const vNameByteArrayW [], .const vNameString []]
        have hC : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.const vNameNativeBinWpW [])
            nativeBinWpCfgK.indTy := .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
        have b3 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 3) (.const vNameString
          []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ4) (.succ (.succ (.succ .zero)))
        have b2 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 2)
          (.const vNameByteArrayW []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ4) (.succ (.succ .zero))
        have b1 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 1)
          (.const vNameByteArrayW []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ4) (.succ .zero)
        have b0 : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ4 (.bvar 0) (.const vNameUInt64W
          []) := by
          simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound8) (bud :=
            budKissat10)
            (env := envKissat10) (U := 0) (v := v0) (Γ := Γ4) .zero
        have h1 := IsDefEqB.appDF hC b3; simp only [VExpr.inst] at h1
        have h2 := IsDefEqB.appDF h1 b2; simp only [VExpr.inst] at h2
        have h3 := IsDefEqB.appDF h2 b1; simp only [VExpr.inst] at h3
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h3 b0
      have h20 : HasTypeB InBound8 budKissat10 envKissat10 0 v0
          [.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2)) (.bvar 1))
            (.bvar 0),
           .const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW [],
           .const vNameString []] (trNatLit 20) (.const vNameUInt64W []) := by
        let Γ5 : List VExpr := [.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3))
          (.bvar 2)) (.bvar 1)) (.bvar 0), .const vNameUInt64W [], .const vNameByteArrayW [],
          .const vNameByteArrayW [], .const vNameString []]
        have hU64Eq : IsDefEqB InBound8 budKissat10 envKissat10 0 v0 Γ5
            (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
          simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
            IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
              (U := 0) (v := v0) (Γ := Γ5) (ls := []) hU64Df rfl (by simp) hOkU64Df
        exact .defeq (hB1 v0) (.symm hU64Eq) (trNatLit_hasTypeB hZ hS hOkZ hOkS 20)
      refine ⟨⟨fun c ls h => by
            injection h with h1 h2; subst h1; subst h2
            exact ⟨_, hEv, rfl, by simp, rfl⟩,
          (fun _ _ h => nomatch h)⟩,
        (fun _ _ h => nomatch h), fun A b h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨.succ .zero, _, trivial, hB1 v0, rfl, hStrT,
            .lamDF (hB1 v0) hBAT (.lamDF (hB1 v0) hBAT (.lamDF (hB1 v0) hU64T
              (.lamDF (hB0 v0) hWp4Ty h20)))⟩⟩
    · -- Step 7: `vNativeBinWpDeclK` (`PropK4Cfg`)
      have hWpR' : envKissat10.constants nativeBinWpCfgK.indNm.mkRec =
          some ⟨1, nativeBinWpCfgK.recTy⟩ := by
        have hRecEq : vNativeBinWpDeclK.recTypeExpr 0
            (vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl])) =
            nativeBinWpCfgK.recTy := by
          have hL0 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty0.2
          have hL1 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty1.2
          have hL2 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty2.2
          have hL3 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.ty3.2
          have hLe0 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e0.2
          have hLe1 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e1.2
          have hLe2 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e2.2
          have hLe3 := vExpr_liftN_wf00 nativeBinWpCfgK_wf.e3.2
          have hI0 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty0.1
          have hI1 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty1.1
          have hI2 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty2.1
          have hI3 := vExpr_instL_wf00 nativeBinWpCfgK_wf.ty3.1
          have hIe0 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e0.1
          have hIe1 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e1.1
          have hIe2 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e2.1
          have hIe3 := vExpr_instL_wf00 nativeBinWpCfgK_wf.e3.1
          simp [← nativeBinWpCfgK_decl_eq, PropK4Cfg.decl, VInductDecl.recTypeExpr,
            VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
            VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
            VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
            VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.foralls,
            VExpr.apps, VExpr.bvars, VLevel.params, VExpr.liftN, hL0, hL1, hL2, hL3, hLe0, hLe1,
            hLe2, hLe3, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3,
            PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4]
        exact hRecEq ▸ hWpRec
      exact vPropK4Decl_defeqs_synInvB boundedHierarchy8 budKissat10 envKissat10 nativeBinWpCfgK_wf
        hWp hWpC hWpR' (fun _ _ => hStrT) (fun _ _ => hBAT) (fun _ _ => hBAT) (fun _ _ => hU64T)
        (fun _ _ => hSymT) (fun _ _ => hB0T) (fun _ _ => hB1T) (fun _ _ => hWorkT)
        (fun df uE hm' hok => by
          have hu7 := budKissat10_okDefEq_bounds.1 hm' uE rfl hok
          exact ⟨by show uE + 1 ≤ 8; omega, hOkWp, hOkWpC, (hWpOkR uE).mpr hu7⟩) hm
    · -- Step 6: `vEqDecl`
      exact vEqDecl_defeqs_synInvB boundedHierarchy8 budKissat10 envKissat10
        hEq hEqR hEqRec
        (fun df uE u hm' hok => by
          obtain ⟨hu5, huE7⟩ := budKissat10_okDefEq_bounds.2.1 hm' uE u rfl hok
          exact ⟨by show uE + 1 ≤ 8; omega, by show u + 1 ≤ 8; omega,
            (hEqOk u).mpr hu5, (hEqROk u).mpr hu5, (hEqOkR uE u).mpr ⟨hu5, huE7⟩⟩) hm
    · -- Step 5: `vByteArrayDeclKw`
      exact vNonRecNat1Field_defeqs_synInvB
        (vName_ne_of_root_s (ra := "ByteArray") (rb := "Nat") rfl rfl (by decide))
        hN hOkN hBA hBAMk hBARec hOkBA hOkBAMk ((hBAOkR 1).mpr (by omega))
        (fun df uE hm' hok => by
          have hu7 := budKissat10_okDefEq_bounds.2.2.1 hm' uE rfl hok
          exact ⟨by show uE + 1 ≤ 8; omega, (hBAOkR uE).mpr hu7⟩) hm
    · -- Step 4: `vUInt64DfW`
      refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl _ => ?_⟩
      have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      exact ⟨⟨fun c ls h => by injection h with h1 h2; subst h1; subst h2; exact ⟨_, hU64,
                                 rfl, by simp, rfl⟩,
              fun c ls h => by
                injection h with h1 h2; subst h1; subst h2; exact ⟨_, hN, rfl, by simp, rfl⟩⟩,
        (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    · -- Step 3: `vStringDeclKw`
      exact vNonRecNat1Field_defeqs_synInvB
        (vName_ne_of_root_s (ra := "String") (rb := "Nat") rfl rfl (by decide))
        hN hOkN hStr hStrMk hStrRec hOkStr hOkStrMk ((hStrOkR 1).mpr (by omega))
        (fun df uE hm' hok => by
          have hu7 := budKissat10_okDefEq_bounds.2.2.2.1 hm' uE rfl hok
          exact ⟨by show uE + 1 ≤ 8; omega, (hStrOkR uE).mpr hu7⟩) hm
    · -- Step 2: `vNatDecl`
      exact vNatDecl_defeqs_synInvB hN hZ hS hNRec
        (fun df uE hm' hok => by
          have hu7 := budKissat10_okDefEq_bounds.2.2.2.2 hm' uE rfl hok
          exact ⟨by show uE + 1 ≤ 8; omega, hOkN, hOkZ, hOkS, (hNatOkR uE).mpr hu7⟩) hm
  exact {
    pi_inv := fun df _ hd _ _ =>
      ⟨fun _ _ h => (hAllDf df hd).2.1.1 _ _ h |>.elim,
       fun _ _ h => (hAllDf df hd).2.1.2 _ _ h |>.elim⟩
    no_sort := fun df hd => (hAllDf df hd).1
    no_forallE := fun df hd => (hAllDf df hd).2.1
    no_app := fun df hd => (hAllDf df hd).2.2.1
    const_ty := fun df us hd hl hok => ((hAllDf df hd).2.2.2 us hl hok).1
    lam_ty := fun df us hd hl hok => ((hAllDf df hd).2.2.2 us hl hok).2
    const_ty_equiv := fun hc hl1 hl2 hw1 hw2 hleq hok =>
      match envKissat10_constants_cases hc with
      | Or.inl hP => envKissat10_prefix5_const_ty_equiv hP hc hl1 hl2 hw1 hw2 hleq hok
      | Or.inr hT => envKissat10_tail5_const_ty_equiv hT hc hl1 hl2 hw1 hw2 hleq hok
  }

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 nativeBinWpCfg
#assert_std3 nativeBinWpCfg_decl_eq
#assert_std3 nativeBinWpCfgK
#assert_std3 nativeBinWpCfgK_decl_eq
#assert_std3 nativeBinWpCfgK_wf
#assert_std3 isKissatPrefix5Const
#assert_std3 isKissatTail5Const
#assert_std3 envKissat10_constants_cases
#assert_std3 envKissat10_falseRec_cert
#assert_std3 envKissat10_defeqs_cases
#assert_std3 budKissat10_okDefEq_bounds
#assert_std3 vNatDecl_defeqs_synInvB
#assert_std3 vNonRecNat1Field_defeqs_synInvB
#assert_std3 defEqsSynInvB_kissat10

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvSynInv
