/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Phase-4 Zero-Hypothesis (`isForall = false`) Dynamic Pin-Gate Witness
(`SingleFile/UnivV2PinDynWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` FFI hooks, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) compile-time `#eval`-verified `0`-hypothesis
(`isForall = false`) witness exercising **ALL `5`** branches of `P4-PinDyn`:

1. **Empty `env` (`Spec.VEnv.empty`, `{}`) & Compiled C0 Miss Elimination (`Mem 64`):**
   - Empty `LkEnv` fails `lkSfEnvPassesPins` on BOTH `mv_kissat_cic` (`8192, 20`) and `mv_kissat`
     (`65536, 0`),
   - Live `Mem 64` `Func.wpRoInd` executions of compiled `lk_sf_v2_native_bin_cb`,
     `lk_sf_v2_mode_v_cb`, `lk_sf_v2_native_bin5_cb`, and unified `lk_sf_v2_accel_cb` returning
     `0#64` (miss!) with ZERO global `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!
2. **Exact `2,018`-Byte `LKMV` Pin-Blob Decoding (`mv_kissat_cic`, `mv_kissat_cic_64k`,
   `mv_kissat`):**
   - Exact `length = 2018`, `decodeU64LE = 2018`, `decodeLkmvBlob = some (kwPinBlob ...)`,
     `resOkHead = prodMkHead = csWithinHead = none`, `12` pins including `"ByteArray.mk"`.
3. **Concrete `WFStd3CastB (fun k => k ≤ 8)` `mv_kissat_cic` (`8192, 20`) 12-Pin Pass Witness:**
   - Concrete `lkenvPinWit8K` dynamically passing ALL `12` pins of `mv_kissat_cic` (`8192, 20`)
     with `LkDefEqRel ... (.lit (.natVal 20))`,
   - Concrete `WFStd3CastB (fun k => k ≤ 8)` `envKissat9Param ... 8192 20` satisfying
     `VEnvHasNatRec1`, `VEnvHasByteArrayRec1`, `VEnvHasNativeBinWpRec0`, universal byte-level
     index uniqueness (`b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = 8192`), AND `MR 105`
     `bvSolve_kissatUnsat_alignedSlabIndep_20` (`= 20#64`)!
4. **Concrete `MR 147` `envV2Nb5Kissat` Dynamic Compatibility Witness (`= 20#64`):**
   - `nv_v2Nb5EnvPinnedFaithfulB8_kissat` + `bvSolve_kissatUnsat_evalNativeBinRc_20`!
5. **Concrete Honest Obstruction Witness (`mv_kissat`, `stubRet = 0`):**
   - Concrete `lkenvPinWit64K0` passing ALL `12` pins of baked-in `mv_kissat` (`65536, 0`) with
     `LkDefEqRel ... (.lit (.natVal 0))`, paired with `WFStd3CastB (fun k => k ≤ 8)`
     `envKissat9ModeV` (`stubRet = 0`, `VEnvHasNatRec1`) PROVABLY refuting
     `IsDefEqCastB ... (evalNativeBinRc ...) (trNatLit 20) Nat`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.EngineWpState
open Accel.Qbe3WpKernelSound
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.Wp2
open SingleFile.ByteSemBridge SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.NativeBinMulti
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivMetaIndPreserveBase SingleFile.UnivMetaIndPreserveStepCore
open SingleFile.UnivMetaIndPreserveWitness
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissatGEnvTrEnv
open SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp
open SingleFile.UnivV2KissatPosWitNb5Env SingleFile.UnivV2KissatPosWitNb5
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinDynTop SingleFile.UnivV2PinDynKissat
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinDynWitness leaked arch imports: {arch.toList}"

public section

/-- Concrete `LkEnv` passing ALL `12` pins of CIC-faithful `mv_kissat_cic` (`8192, 20`). -/
@[expose] def lkenvPinWit8K : LkEnv :=
  { constants := (kwPinSpecs kissatWorkCap8K 20).map fun p => (p.name, p.expected) }

/-- Concrete `LkEnv` passing ALL `12` pins of baked-in `mv_kissat` (`65536, 0`). -/
@[expose] def lkenvPinWit64K0 : LkEnv :=
  { constants := (kwPinSpecs kissatWorkCap 0).map fun p => (p.name, p.expected) }

end

private theorem lkEnv_find?_of_map_pin {specs : List LkSfPinSpec}
    (hnd : (specs.map LkSfPinSpec.name).Nodup) {p : LkSfPinSpec} (hp : p ∈ specs) :
    ({ constants := specs.map fun q => (q.name, q.expected) } : LkEnv).find? p.name =
      some p.expected := by
  induction specs with
  | nil => cases hp
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [LkEnv.find?, List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp
    · have hne : q.name ≠ p.name := fun heq => hnd.1 ⟨p, hmem, heq.symm⟩
      simp only [beq_eq_false_iff_ne.mpr hne]
      exact ih hnd.2 hmem

private def mkLkN : List String → LkName
  | [] => .anonymous
  | s :: rest => .str (mkLkN rest) s.toUTF8.toList

private theorem mkLkN_inj : Function.Injective mkLkN := by
  intro l1 l2 h
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [mkLkN] at h
  | cons a as ih =>
    cases l2 with
    | nil => simp [mkLkN] at h
    | cons b bs =>
      simp only [mkLkN] at h
      injection h with h1 h2
      exact congr (congrArg List.cons (String.toUTF8_toList_inj h2)) (ih h1)

private theorem vNameRoot_ne {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList)
    (hb : vNameRoot b = some rb.toUTF8.toList) (hne : ra ≠ rb) : a ≠ b :=
  fun heq => hne (String.toUTF8_toList_inj (Option.some.inj (ha.symm.trans (heq ▸ hb))))

private theorem list_contains_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : ∀ x ∈ l, x ≠ a) : l.contains a = false := by
  rw [List.contains_eq_mem, decide_eq_false_iff_not]; exact fun hm => h a hm rfl

private def vExprHeadRoot : VExpr → Option (List UInt8)
  | .const nm _ => vNameRoot nm
  | .app f _ => vExprHeadRoot f
  | .lam _ b => vExprHeadRoot b
  | _ => none

private theorem vDefEq_lhs_ne_of_headRoot (r1 r2 : String) {df1 df2 : VDefEq}
    (h1 : vExprHeadRoot df1.lhs = some r1.toUTF8.toList)
    (h2 : vExprHeadRoot df2.lhs = some r2.toUTF8.toList) (hne : r1 ≠ r2) : df1.lhs ≠ df2.lhs :=
  fun heq => hne (String.toUTF8_toList_inj (Option.some.inj (h1.symm.trans (heq ▸ h2))))

private theorem vDefEq_lhs_ne_of_some_none {df1 df2 : VDefEq}
    (h1 : (vExprHeadRoot df1.lhs).isSome = true) (h2 : vExprHeadRoot df2.lhs = none) :
    df1.lhs ≠ df2.lhs :=
  fun heq => by rw [heq, h2] at h1; cases h1

private theorem list_nodup_map {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨x, hx, hfx⟩ => hl.1 (hf hfx ▸ hx), ih hl.2⟩

private theorem witPinEnv_passes (workCap stubRet : Nat) :
    lkSfEnvPassesPins
      { constants := (kwPinSpecs workCap stubRet).map fun p => (p.name, p.expected) }
      (kwPinSpecs workCap stubRet) := by
  have hnd : ((kwPinSpecs workCap stubRet).map LkSfPinSpec.name).Nodup := by
    have htags : ([["Nat"], ["zero", "Nat"], ["succ", "Nat"], ["String"], ["mk", "String"],
        ["UInt64"], ["ByteArray"], ["mk", "ByteArray"], ["NativeBinWp"],
        ["mk_bv_unsat", "NativeBinWp"], ["evalNativeBinRc"], ["bvSolveRc"]] :
        List (List String)).Nodup := by decide
    exact list_nodup_map mkLkN_inj htags
  refine ⟨by simp [kwPinSpecs], fun p hp => ⟨p.expected, lkEnv_find?_of_map_pin hnd hp, ?_⟩⟩
  simp only [kwPinSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lkSfPinMatchesInfo]

private theorem budKissat6_ok_extra :
    budKissat6.okConst vNameNat.mkRec [1] ∧
    budKissat6.okDefEq natIotaZeroDfK [1] ∧
    budKissat6.okDefEq natIotaSuccDfK [1] ∧
    budKissat6.okConst vNameByteArray.mkRec [1] ∧
    budKissat6.okDefEq (struct1IotaDfK vNameByteArray vNameByteArrayMk) [1] := by
  have h1le7 : InBound7 1 := show (1 : Nat) ≤ 7 by decide
  have hNatRest : vNatDecl.kDefEq? = none ∧ vNatDecl.structEtaDefEq? = none ∧
      vNatDecl.projRedDefEqs = [] ∧ vNatDecl.unitEqDefEq? = none := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?,
        VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, vNatDecl]
  have hNatIota : vNatDecl.iotaDefEqs = [natIotaZeroDfK, natIotaSuccDfK] := by
    have h := vNatDecl_allDefEqs_eq
    simpa [VInductDecl.allDefEqs, hNatRest.1, hNatRest.2.1, hNatRest.2.2.1, hNatRest.2.2.2] using h
  have hNat2 : budKissat2.okConst vNameNat.mkRec [1] ∧
      budKissat2.okDefEq natIotaZeroDfK [1] ∧
      budKissat2.okDefEq natIotaSuccDfK [1] := by
    refine ⟨?_, ?_, ?_⟩
    · simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl, elimUnivOfRec,
        vNameNat, vNameNatZero, vNameNatSucc, VName.mkRec, VName.appendStr, VName.mkStr1,
        VName.mkStr2, h1le7]
    · dsimp only [budKissat2, addInductBudget]
      rw [hNatIota, hNatRest.1, hNatRest.2.1, hNatRest.2.2.1, hNatRest.2.2.2]
      simp [elimUnivOfRec, vNatDecl, h1le7]
    · dsimp only [budKissat2, addInductBudget]
      rw [hNatIota, hNatRest.1, hNatRest.2.1, hNatRest.2.2.1, hNatRest.2.2.2]
      simp [elimUnivOfRec, vNatDecl, h1le7]
  have hNeDf : ∀ {df1 df2 : VDefEq}, df1.lhs ≠ df2.lhs → df1 ≠ df2 := fun h heq => h (by rw [heq])
  have hneNB : vNameNat ≠ VName.mkStr1 "ByteArray" := VName.mkStr1_ne_of_ne (by decide)
  have hBaRest : vByteArrayDeclKw.kDefEq? = none ∧ vByteArrayDeclKw.unitEqDefEq? = none ∧
      vByteArrayDeclKw.structEtaDefEq? = some (struct1EtaDfK vNameByteArray vNameByteArrayMk) ∧
      vByteArrayDeclKw.projRedDefEqs = [struct1ProjRedDfK vNameByteArray vNameByteArrayMk] := by
    refine ⟨rfl, by simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vByteArrayDeclKw],
      ?_, ?_⟩
    · simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
        VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.numParams,
        VInductDecl.indLvls, mkStructProjs,
        VExpr.hasConst, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.instL,
        VExpr.instList, VLevel.params, VLevel.inst, vByteArrayDeclKw, struct1EtaDfK,
        struct1Proj0, vNameByteArray, vNameByteArrayMk, hneNB]
    · simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, VInductDecl.isRec,
        VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.numParams,
        VInductDecl.indLvls, mkStructProjs, mkStructProj,
        VExpr.hasConst, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN,
        VExpr.instL, VExpr.instList, VLevel.params, VLevel.inst, vByteArrayDeclKw,
        struct1ProjRedDfK, struct1Proj0, vNameByteArray, vNameByteArrayMk, hneNB]
  have hBaIota : vByteArrayDeclKw.iotaDefEqs =
      [struct1IotaDfK vNameByteArray vNameByteArrayMk] := by
    have h := vByteArrayDeclKw_allDefEqs_eq
    simp only [VInductDecl.allDefEqs, hBaRest.1, hBaRest.2.1, hBaRest.2.2.1, hBaRest.2.2.2,
      Option.toList, List.append_nil] at h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    match hi : vByteArrayDeclKw.iotaDefEqs with
    | [x] =>
      rw [hi] at h; injection h with h1 _; subst h1; rfl
    | [] => rw [hi] at hlen; simp at hlen
    | _ :: _ :: _ => rw [hi] at hlen; simp at hlen
  have hBa5 : budKissat5.okConst vNameByteArray.mkRec [1] ∧
      budKissat5.okDefEq (struct1IotaDfK vNameByteArray vNameByteArrayMk) [1] := by
    refine ⟨?_, ?_⟩
    · simp [budKissat5, addInductBudget, VInductDecl.indNames, vByteArrayDeclKw, elimUnivOfRec,
        vNameByteArray, VName.mkRec, VName.appendStr, VName.mkStr1, h1le7]
    · dsimp only [budKissat5, addInductBudget]
      rw [hBaIota, hBaRest.1, hBaRest.2.1, hBaRest.2.2.1, hBaRest.2.2.2]
      simp [elimUnivOfRec, vByteArrayDeclKw, h1le7]
  have hLiftInd : ∀ {bud : VBudget} {decl : VInductDecl} {P : List Nat → Prop} {c : VName}
      {us : List Nat},
      decl.indNames.contains c = false →
      (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false →
      (decl.types.map fun it => it.name.mkRec).contains c = false →
      bud.okConst c us →
      (addInductBudget (InBound := InBound7) bud decl P).okConst c us := by
    intro bud decl P c us h1 h2 h3 hok
    dsimp only [addInductBudget]; rw [h1, h2, h3]; exact hok
  have hLiftIndDf : ∀ {bud : VBudget} {decl : VInductDecl} {P : List Nat → Prop} {df : VDefEq}
      {us : List Nat},
      df ∉ decl.allDefEqs → bud.okDefEq df us →
      (addInductBudget (InBound := InBound7) bud decl P).okDefEq df us := by
    intro bud decl P df us hnm hok
    have h1 : ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) := fun h => hnm (by
      unfold VInductDecl.allDefEqs; rcases h with h | h <;> simp [h])
    have h2 : ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
        df ∈ decl.unitEqDefEq?.toList) := fun h => hnm (by
      unfold VInductDecl.allDefEqs; rcases h with h | h | h <;> simp [h])
    dsimp only [addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
  have hNotStr : ∀ {a : VName} {r : String}, vNameRoot a = some r.toUTF8.toList → r ≠ "String" →
      vStringDeclKw.indNames.contains a = false ∧
      (vStringDeclKw.types.flatMap fun it => it.ctors.map VInductCtor.name).contains a = false ∧
      (vStringDeclKw.types.map fun it => it.name.mkRec).contains a = false := fun ha hne =>
    ⟨list_contains_false_of_ne (by
       intro x hx; simp [VInductDecl.indNames, vStringDeclKw] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm),
     list_contains_false_of_ne (by
       intro x hx; simp [vStringDeclKw] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm),
     list_contains_false_of_ne (by
       intro x hx; simp [vStringDeclKw] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm)⟩
  have hNotBa : ∀ {a : VName} {r : String}, vNameRoot a = some r.toUTF8.toList → r ≠ "ByteArray" →
      vByteArrayDeclKw.indNames.contains a = false ∧
      (vByteArrayDeclKw.types.flatMap fun it => it.ctors.map VInductCtor.name).contains a = false ∧
      (vByteArrayDeclKw.types.map fun it => it.name.mkRec).contains a = false := fun ha hne =>
    ⟨list_contains_false_of_ne (by
       intro x hx; simp [VInductDecl.indNames, vByteArrayDeclKw] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm),
     list_contains_false_of_ne (by
       intro x hx; simp [vByteArrayDeclKw] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm),
     list_contains_false_of_ne (by
       intro x hx; simp [vByteArrayDeclKw] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm)⟩
  have hNotEq : ∀ {a : VName} {r : String}, vNameRoot a = some r.toUTF8.toList → r ≠ "Eq" →
      vEqDecl.indNames.contains a = false ∧
      (vEqDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains a = false ∧
      (vEqDecl.types.map fun it => it.name.mkRec).contains a = false := fun ha hne =>
    ⟨list_contains_false_of_ne (by
       intro x hx; simp [VInductDecl.indNames, vEqDecl] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm),
     list_contains_false_of_ne (by
       intro x hx; simp [vEqDecl] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm),
     list_contains_false_of_ne (by
       intro x hx; simp [vEqDecl] at hx
       rw [hx]; exact vNameRoot_ne rfl ha hne.symm)⟩
  have hNS := hNotStr (a := vNameNat.mkRec) rfl (by decide)
  have hNat3 : budKissat3.okConst vNameNat.mkRec [1] ∧
      budKissat3.okDefEq natIotaZeroDfK [1] ∧ budKissat3.okDefEq natIotaSuccDfK [1] :=
    ⟨hLiftInd hNS.1 hNS.2.1 hNS.2.2 hNat2.1,
     hLiftIndDf (by
       rw [vStringDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro (h | h | h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "String" rfl rfl (by decide) (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_some_none rfl rfl (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "String" rfl rfl (by decide)
           (congrArg VDefEq.lhs h)) hNat2.2.1,
     hLiftIndDf (by
       rw [vStringDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro (h | h | h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "String" rfl rfl (by decide) (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_some_none rfl rfl (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "String" rfl rfl (by decide)
           (congrArg VDefEq.lhs h)) hNat2.2.2⟩
  have hNat4 : budKissat4.okConst vNameNat.mkRec [1] ∧
      budKissat4.okDefEq natIotaZeroDfK [1] ∧ budKissat4.okDefEq natIotaSuccDfK [1] :=
    ⟨by dsimp only [budKissat4, budAddDefn]
        rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide))]; exact hNat3.1,
     by dsimp only [budKissat4, budAddDefn]
        rw [ite_eq_right (hNeDf (vDefEq_lhs_ne_of_headRoot "Nat" "UInt64" rfl rfl (by decide)))]
        exact hNat3.2.1,
     by dsimp only [budKissat4, budAddDefn]
        rw [ite_eq_right (hNeDf (vDefEq_lhs_ne_of_headRoot "Nat" "UInt64" rfl rfl (by decide)))]
        exact hNat3.2.2⟩
  have hNB := hNotBa (a := vNameNat.mkRec) rfl (by decide)
  have hNat5 : budKissat5.okConst vNameNat.mkRec [1] ∧
      budKissat5.okDefEq natIotaZeroDfK [1] ∧ budKissat5.okDefEq natIotaSuccDfK [1] :=
    ⟨hLiftInd hNB.1 hNB.2.1 hNB.2.2 hNat4.1,
     hLiftIndDf (by
       rw [vByteArrayDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro (h | h | h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "ByteArray" rfl rfl (by decide)
           (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_some_none rfl rfl (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "ByteArray" rfl rfl (by decide)
           (congrArg VDefEq.lhs h)) hNat4.2.1,
     hLiftIndDf (by
       rw [vByteArrayDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro (h | h | h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "ByteArray" rfl rfl (by decide)
           (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_some_none rfl rfl (congrArg VDefEq.lhs h)
       · exact vDefEq_lhs_ne_of_headRoot "Nat" "ByteArray" rfl rfl (by decide)
           (congrArg VDefEq.lhs h)) hNat4.2.2⟩
  have hNE := hNotEq (a := vNameNat.mkRec) rfl (by decide)
  have hBE := hNotEq (a := vNameByteArray.mkRec) rfl (by decide)
  exact ⟨hLiftInd hNE.1 hNE.2.1 hNE.2.2 hNat5.1,
    hLiftIndDf (by
      rw [vEqDecl_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;>
        exact vDefEq_lhs_ne_of_headRoot "Nat" "Eq" rfl rfl (by decide) (congrArg VDefEq.lhs h))
      hNat5.2.1,
    hLiftIndDf (by
      rw [vEqDecl_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;>
        exact vDefEq_lhs_ne_of_headRoot "Nat" "Eq" rfl rfl (by decide) (congrArg VDefEq.lhs h))
      hNat5.2.2,
    hLiftInd hBE.1 hBE.2.1 hBE.2.2 hBa5.1,
    hLiftIndDf (by
      rw [vEqDecl_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;>
        exact vDefEq_lhs_ne_of_headRoot "ByteArray" "Eq" rfl rfl (by decide)
          (congrArg VDefEq.lhs h)) hBa5.2⟩

private theorem liftBud6_to_9_const {symNat b0Nat b1Nat workCap stubRet : Nat}
    {c : VName} {us : List Nat}
    (h1 : c ≠ vNameNativeBinWp) (h2 : c ≠ vNameNativeBinWpCtor) (h3 : c ≠ vNameNativeBinWp.mkRec)
    (hok : budKissat6.okConst c us) :
    (budKissat9Param symNat b0Nat b1Nat workCap stubRet).okConst c us := by
  have h7 : (budKissat7Param symNat b0Nat b1Nat workCap).okConst c us := by
    have hc1 : (vWpDeclParam symNat b0Nat b1Nat workCap).indNames.contains c = false :=
      list_contains_false_of_ne (by
        intro x hx; simp [VInductDecl.indNames, vWpDeclParam] at hx; rw [hx]; exact h1.symm)
    have hc2 : ((vWpDeclParam symNat b0Nat b1Nat workCap).types.flatMap fun it =>
        it.ctors.map VInductCtor.name).contains c = false :=
      list_contains_false_of_ne (by
        intro x hx; simp [vWpDeclParam] at hx; rw [hx]; exact h2.symm)
    have hc3 : ((vWpDeclParam symNat b0Nat b1Nat workCap).types.map fun it =>
        it.name.mkRec).contains c = false :=
      list_contains_false_of_ne (by
        intro x hx; simp [vWpDeclParam] at hx; rw [hx]; exact h3.symm)
    dsimp only [budKissat7Param, addInductBudget]; rw [hc1, hc2, hc3]; exact hok
  dsimp only [budKissat9Param, budKissat8Param, budAddDefn]
  by_cases hb : c = vNameBvSolveRc
  · rw [ite_eq_left hb]; trivial
  · rw [ite_eq_right hb]
    by_cases he : c = vNameEvalNativeBinRc
    · rw [ite_eq_left he]; trivial
    · rw [ite_eq_right he]; exact h7

private theorem liftBud6_to_9_df {symNat b0Nat b1Nat workCap stubRet : Nat}
    {df : VDefEq} {us : List Nat}
    (hnm : df ∉ (vWpDeclParam symNat b0Nat b1Nat workCap).allDefEqs)
    (hok : budKissat6.okDefEq df us) :
    (budKissat9Param symNat b0Nat b1Nat workCap stubRet).okDefEq df us := by
  have h7 : (budKissat7Param symNat b0Nat b1Nat workCap).okDefEq df us := by
    have h1 : ¬ (df ∈ (vWpDeclParam symNat b0Nat b1Nat workCap).iotaDefEqs ∨
        df ∈ (vWpDeclParam symNat b0Nat b1Nat workCap).kDefEq?.toList) := fun h => hnm (by
      unfold VInductDecl.allDefEqs; rcases h with h | h <;> simp [h])
    have h2 : ¬ (df ∈ (vWpDeclParam symNat b0Nat b1Nat workCap).structEtaDefEq?.toList ∨
        df ∈ (vWpDeclParam symNat b0Nat b1Nat workCap).projRedDefEqs ∨
        df ∈ (vWpDeclParam symNat b0Nat b1Nat workCap).unitEqDefEq?.toList) := fun h => hnm (by
      unfold VInductDecl.allDefEqs; rcases h with h | h | h <;> simp [h])
    dsimp only [budKissat7Param, addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
  dsimp only [budKissat9Param, budKissat8Param, budAddDefn]
  by_cases hb : df = vBvSolveDf symNat
  · rw [ite_eq_left hb]; trivial
  · rw [ite_eq_right hb]
    by_cases he : df = vEvalBinDf stubRet
    · rw [ite_eq_left he]; trivial
    · rw [ite_eq_right he]; exact h7

private theorem envKissat9_has_recs (symNat b0Nat b1Nat workCap stubRet : Nat)
    {bud : VBudget} (hLE : (budKissat9Param symNat b0Nat b1Nat workCap stubRet).LE bud) :
    VEnvHasNatRec1 bud (envKissat9Param symNat b0Nat b1Nat workCap stubRet) ∧
    VEnvHasByteArrayRec1 bud (envKissat9Param symNat b0Nat b1Nat workCap stubRet) ∧
    VEnvHasNativeBinWpRec0 bud (envKissat9Param symNat b0Nat b1Nat workCap stubRet)
      (vSymExpr symNat) b0Nat b1Nat workCap := by
  have hOk6 := budKissat6_ok_lookups
  have hOkE := budKissat6_ok_extra
  have hC6 := envKissat6_const_lookups
  have h69 : envKissat6.LE (envKissat9Param symNat b0Nat b1Nat workCap stubRet) := by
    have h67 : envKissat6.LE (envKissat7Param symNat b0Nat b1Nat workCap) :=
      ⟨fun c ci hc => by
        rw [envKissat7Param_const_eq]
        have h1 : c ≠ vNameNativeBinWp := fun h => by
          subst h; rw [envKissat6_fresh_of_root (r := "NativeBinWp") rfl (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)] at hc; cases hc
        have h2 : c ≠ vNameNativeBinWpCtor := fun h => by
          subst h; rw [envKissat6_fresh_of_root (r := "NativeBinWp") rfl (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)] at hc; cases hc
        have h3 : c ≠ vNameNativeBinWp.mkRec := fun h => by
          subst h; rw [envKissat6_fresh_of_root (r := "NativeBinWp") rfl (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)] at hc; cases hc
        simp [h1, h2, h3, hc],
       fun df hd => by rw [envKissat7Param_defeqs_iff]; exact Or.inl hd⟩
    have h78 : (envKissat7Param symNat b0Nat b1Nat workCap).LE
        (envKissat8Param symNat b0Nat b1Nat workCap stubRet) :=
      ⟨fun c ci hc => by
        rw [envKissat8Param_const_eq]
        have hne : c ≠ vNameEvalNativeBinRc := fun h => by
          subst h; rw [envKissat7Param_const_eq] at hc
          rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
            ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
            ite_eq_right (vNameRoot_ne rfl rfl (by decide))] at hc
          rw [envKissat6_fresh_of_root (r := "evalNativeBinRc") rfl (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)] at hc; cases hc
        rw [ite_eq_right hne]; exact hc,
       fun _ hd => Or.inl hd⟩
    have h89 : (envKissat8Param symNat b0Nat b1Nat workCap stubRet).LE
        (envKissat9Param symNat b0Nat b1Nat workCap stubRet) :=
      ⟨fun c ci hc => by
        rw [envKissat9Param_const_eq]
        have hne : c ≠ vNameBvSolveRc := fun h => by
          subst h; rw [envKissat8Param_const_eq, envKissat7Param_const_eq] at hc
          rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
            ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
            ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
            ite_eq_right (vNameRoot_ne rfl rfl (by decide))] at hc
          rw [envKissat6_fresh_of_root (r := "bvSolveRc") rfl (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)] at hc; cases hc
        rw [ite_eq_right hne]; exact hc,
       fun _ hd => Or.inl hd⟩
    exact Spec.VEnv.le_trans (Spec.VEnv.le_trans h67 h78) h89
  have hNatRec6 : envKissat6.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩ := by
    rw [envKissat6_const_eq, envKissat5_const_eq, envKissat4_const_eq, envKissat3_const_eq,
      envKissat2_const_eq]
    rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide))]
    simp
  have hBaRec6 : envKissat6.constants vNameByteArray.mkRec =
      some ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩ := by
    rw [envKissat6_const_eq, envKissat5_const_eq]
    rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide))]
    simp
  have hNatDf6 : envKissat6.defeqs natIotaZeroDfK ∧ envKissat6.defeqs natIotaSuccDfK := by
    refine ⟨?_, ?_⟩ <;>
    · rw [envKissat6_defeqs_iff, envKissat5_defeqs_iff, envKissat4_defeqs_iff,
        envKissat3_defeqs_iff, envKissat2_defeqs_iff]
      simp
  have hBaDf6 : envKissat6.defeqs (struct1IotaDfK vNameByteArray vNameByteArrayMk) := by
    rw [envKissat6_defeqs_iff, envKissat5_defeqs_iff]; simp
  have hU64Df6 : envKissat6.defeqs vUInt64DfW := by
    rw [envKissat6_defeqs_iff, envKissat5_defeqs_iff, envKissat4_defeqs_iff]; simp
  have hWpC : (envKissat9Param symNat b0Nat b1Nat workCap stubRet).constants vNameNativeBinWp =
      some ⟨0, wpIndTyK⟩ := by
    rw [envKissat9Param_const_eq, envKissat8Param_const_eq, envKissat7Param_const_eq]
    rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide))]
    simp [vNameNativeBinWp, vNameNativeBinWpCtor, VName.mkRec, VName.appendStr, VName.mkStr1,
      VName.mkStr2]
  have hWpCtor : (envKissat9Param symNat b0Nat b1Nat workCap stubRet).constants
      vNameNativeBinWpCtor = some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
        [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap]⟩ := by
    rw [envKissat9Param_const_eq, envKissat8Param_const_eq, envKissat7Param_const_eq]
    have hneRec : vNameNativeBinWpCtor ≠ vNameNativeBinWp.mkRec := fun h =>
      (by decide : "mk_bv_unsat" ≠ "rec") (String.toUTF8_toList_inj (by injection h))
    rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)), ite_eq_right hneRec]
    simp [wpCtorTyK]
  have hWpRec : (envKissat9Param symNat b0Nat b1Nat workCap stubRet).constants
      vNameNativeBinWp.mkRec = some ⟨1, wpRecTyK symNat b0Nat b1Nat workCap⟩ := by
    rw [envKissat9Param_const_eq, envKissat8Param_const_eq, envKissat7Param_const_eq]
    rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide))]
    simp
  have hWpOk : bud.okConst vNameNativeBinWp [] ∧ bud.okConst vNameNativeBinWpCtor [] ∧
      bud.okConst vNameNativeBinWp.mkRec [0] := by
    have h0le7 : InBound7 0 := show (0 : Nat) ≤ 7 by decide
    have h7 : (budKissat7Param symNat b0Nat b1Nat workCap).okConst vNameNativeBinWp [] ∧
        (budKissat7Param symNat b0Nat b1Nat workCap).okConst vNameNativeBinWpCtor [] ∧
        (budKissat7Param symNat b0Nat b1Nat workCap).okConst vNameNativeBinWp.mkRec [0] := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [budKissat7Param, addInductBudget, VInductDecl.indNames, vWpDeclParam,
          elimUnivOfRec, vNameNativeBinWp, vNameNativeBinWpCtor, VName.mkRec, VName.appendStr,
          VName.mkStr1, VName.mkStr2, h0le7]
    have hL7 : ∀ {c us}, (budKissat7Param symNat b0Nat b1Nat workCap).okConst c us →
        bud.okConst c us := fun {c us} h => hLE.1 _ _ (by
      dsimp only [budKissat9Param, budKissat8Param, budAddDefn]
      by_cases hb : c = vNameBvSolveRc
      · rw [ite_eq_left hb]; trivial
      · rw [ite_eq_right hb]
        by_cases he : c = vNameEvalNativeBinRc
        · rw [ite_eq_left he]; trivial
        · rw [ite_eq_right he]; exact h)
    exact ⟨hL7 h7.1, hL7 h7.2.1, hL7 h7.2.2⟩
  have hWpInst : (wpRecTyK symNat b0Nat b1Nat workCap).instL [.zero] =
      vWpRecPropTy (vSymExpr symNat) b0Nat b1Nat workCap := by
    simp [wpRecTyK, wpMotTyK, wpMinorTyK, vWpRecPropTy, VExpr.apps, VExpr.instL, VLevel.inst,
      vSymExpr_instL, vBAExpr_instL, UnivKissatGEnvEnv.trNatLit_instL]
  have hNotWpDf : ∀ {df : VDefEq},
      df.lhs ≠ (wpIotaDfK symNat b0Nat b1Nat workCap).lhs →
      df.lhs ≠ (wpKDfK symNat b0Nat b1Nat workCap).lhs →
      df ∉ (vWpDeclParam symNat b0Nat b1Nat workCap).allDefEqs := fun h1 h2 hm => by
    rw [vWpDeclParam_allDefEqs_eq] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  have hLC : ∀ {c : VName} {r : String} {us : List Nat},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budKissat6.okConst c us → bud.okConst c us := fun hc hne h =>
    hLE.1 _ _ (liftBud6_to_9_const (vNameRoot_ne hc rfl hne) (vNameRoot_ne hc rfl hne)
      (vNameRoot_ne hc rfl hne) h)
  have hLD : ∀ {df : VDefEq} {r : String} {us : List Nat},
      vExprHeadRoot df.lhs = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budKissat6.okDefEq df us → bud.okDefEq df us := fun {df r us} hdf hne h =>
    hLE.2 _ _ (liftBud6_to_9_df
      (hNotWpDf (vDefEq_lhs_ne_of_headRoot r "NativeBinWp" hdf rfl hne)
        (vDefEq_lhs_ne_of_headRoot r "NativeBinWp" hdf rfl hne)) h)
  refine ⟨⟨h69.1 _ _ hC6.2.1, h69.1 _ _ hC6.2.2.1, h69.1 _ _ hC6.2.2.2.1, h69.1 _ _ hNatRec6,
      h69.2 _ hNatDf6.1, h69.2 _ hNatDf6.2,
      hLC rfl (by decide) hOk6.2.1,
      hLC rfl (by decide) hOk6.2.2.1,
      hLC rfl (by decide) hOk6.2.2.2.1,
      hLC rfl (by decide) hOkE.1,
      hLD rfl (by decide) hOkE.2.1,
      hLD rfl (by decide) hOkE.2.2.1⟩,
    ⟨h69.1 _ _ hC6.2.1, h69.1 _ _ hC6.2.2.2.2.2.2.2.1, h69.1 _ _ hC6.2.2.2.2.2.2.2.2.1,
      h69.1 _ _ hBaRec6, h69.2 _ hBaDf6,
      hLC rfl (by decide) hOk6.2.1,
      hLC rfl (by decide) hOk6.2.2.2.2.2.2.2.1,
      hLC rfl (by decide) hOk6.2.2.2.2.2.2.2.2.1,
      hLC rfl (by decide) hOkE.2.2.2.1,
      hLD rfl (by decide) hOkE.2.2.2.2⟩,
    ⟨h69.1 _ _ hC6.2.2.2.2.1, h69.1 _ _ hC6.2.2.2.2.2.2.2.1, h69.1 _ _ hC6.2.2.2.2.2.2.1,
      h69.2 _ hU64Df6, hWpC, hWpCtor,
      hLC rfl (by decide) hOk6.2.2.2.2.1,
      hLC rfl (by decide) hOk6.2.2.2.2.2.2.2.1,
      hLC rfl (by decide) hOk6.2.2.2.2.2.2.1,
      hLD rfl (by decide) hOk6.2.2.2.2.2.2.2.2.2.2.2,
      hWpOk.1, hWpOk.2.1,
      ⟨1, wpRecTyK symNat b0Nat b1Nat workCap, [0], rfl, hWpRec, hWpInst,
       fun _ hl => by simpa using hl, hWpOk.2.2⟩⟩⟩

private theorem vSymExpr_closed0 (n : Nat) : (vSymExpr n).ClosedN 0 := by
  have hN : ∀ k, (trNatLit k).ClosedN 0 := fun k => by
    induction k with
    | zero => exact trivial
    | succ m ih => exact ⟨trivial, ih⟩
  exact ⟨trivial, hN n⟩

private theorem hasTypeCastB_vSymExpr_9 (symNat b0Nat b1Nat workCap stubRet : Nat)
    {bud : VBudget} (hLE : (budKissat9Param symNat b0Nat b1Nat workCap stubRet).LE bud) :
    HasTypeCastB (fun k => k ≤ 8) bud (envKissat9Param symNat b0Nat b1Nat workCap stubRet)
      ocKissat10 0 (fun _ => 0) [] (vSymExpr symNat) (.const vNameString []) := by
  have ⟨hNat, _, _⟩ := envKissat9_has_recs symNat b0Nat b1Nat workCap stubRet hLE
  have hStrMk : (envKissat9Param symNat b0Nat b1Nat workCap stubRet).constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
    rw [envKissat9Param_const_eq, envKissat8Param_const_eq, envKissat7Param_const_eq]
    rw [ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide)),
      ite_eq_right (vNameRoot_ne rfl rfl (by decide))]
    exact envKissat6_const_lookups.2.2.2.2.2.1
  have hNatT : ∀ n : Nat, HasTypeCastB (fun k => k ≤ 8) bud
      (envKissat9Param symNat b0Nat b1Nat workCap stubRet) ocKissat10 0 (fun _ => 0) []
      (trNatLit n) (.const vNameNat []) := fun n => by
    induction n with
    | zero =>
      exact .constDF hNat.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.1
    | succ m ih =>
      exact .appDF (.constDF hNat.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.2.1) ih
  have hStrMkOk : bud.okConst vNameStringMk [] := hLE.1 _ _ (liftBud6_to_9_const
    (vNameRoot_ne rfl rfl (by decide)) (vNameRoot_ne rfl rfl (by decide))
    (vNameRoot_ne rfl rfl (by decide)) budKissat6_ok_lookups.2.2.2.2.2.1)
  exact .appDF (.constDF hStrMk rfl rfl (fun _ h => (List.not_mem_nil h).elim)
    (fun _ h => (List.not_mem_nil h).elim) .nil hStrMkOk) (hNatT symNat)

public section

/-- **Zero-Hypothesis (`isForall = false`) `P4-PinDyn` Master Witness
(`nv_univV2PinDyn_zero_hyp`):**
exercises EVERY branch of dynamic pin-gated V2 acceleration with `0` hypotheses (`<= std3`):
1. Empty `env` (`{}`) fails `lkSfEnvPassesPins` on `mv_kissat_cic` & `mv_kissat` AND compiled
   `lk_sf_v2_{native_bin,mode_v,native_bin5,accel}_cb` return `0#64` (miss!) on `Mem 64`,
2. Exact `2,018`-byte `decodeLkmvBlob` for `mv_kissat_cic` (`8192, 20`), `mv_kissat_cic_64k`
   (`65536, 20`), and baked-in `mv_kissat` (`65536, 0`),
3. Concrete `WFStd3CastB (fun k => k ≤ 8)` `mv_kissat_cic` 12-pin pass witness proving universal
   byte-level index uniqueness (`b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = 8192`),
   `MR 105` `bvSolve_kissatUnsat_alignedSlabIndep_20` (`= 20#64`), and `LkDefEqRel ... 20`,
4. Concrete `MR 147` `envV2Nb5Kissat` dynamic compatibility (`= 20#64`),
5. Concrete `mv_kissat` (`stubRet = 0`) honest obstruction on `WFStd3CastB (fun k => k ≤ 8)`
   `envKissat9ModeV` proving `¬ IsDefEqCastB ... (evalNativeBinRc ...) (trNatLit 20) Nat`! -/
theorem nv_univV2PinDyn_zero_hyp :
    (¬ lkSfEnvPassesPins ({} : LkEnv) (kwPinSpecs kissatWorkCap8K 20)) ∧
    (¬ lkSfEnvPassesPins ({} : LkEnv) (kwPinSpecs kissatWorkCap 0)) ∧
    (∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_sf_nb_recognize_trigger"
        (fun (_ : Tup Val [i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_nb_cb_gates"
        (fun (_ : Tup Val [i64, i64, i64]) _ (_ : Post [i64]) _ => False) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body (0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    (∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_ro_recognize_wp_trigger"
        (fun (_ : Tup Val [i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_mode_v_cb_gates"
        (fun (_ : Tup Val [i64, i64, i64, i32]) _ (_ : Post [i64]) _ => False) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body (0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    (∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_sf_v2_nb5_recognize"
        (fun (_ : Tup Val [i64, i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_is_ba_mk_name"
        (fun (_ : Tup Val [i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_check_expr_std3"
        (fun (_ : Tup Val [i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_verify_env_pinned"
        (fun (_ : Tup Val [i64, i64, i64, i64]) m (K : Post [i32]) _ => K (0#32, ()) m) →
      Γ.Has "lk_sf_v2_nb5_check_proof"
        (fun (_ : Tup Val [i64, i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_nb5_run_bin"
        (fun (_ : Tup Val [i64, i64, i64]) _ (_ : Post [i64]) _ => False) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body (0#64, 0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    (∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_sf_v2_native_bin_cb"
        (fun (_ : Tup Val [i64, i64, i64, i64]) m (K : Post [i64]) _ => K (0#64, ()) m) →
      Γ.Has "lk_sf_v2_native_bin5_cb"
        (fun (_ : Tup Val [i64, i64, i64, i64, i64]) m (K : Post [i64]) _ => K (0#64, ()) m) →
      Γ.Has "lk_sf_v2_mode_v_cb"
        (fun (_ : Tup Val [i64, i64, i64, i64]) m (K : Post [i64]) _ => K (0#64, ()) m) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body (0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    (mv_kissat_cic.length = 2018 ∧ decodeU64LE mv_kissat_cic = 2018 ∧
      decodeLkmvBlob mv_kissat_cic = some (kwPinBlob kissatWorkCap8K 20)) ∧
    (mv_kissat_cic_64k.length = 2018 ∧ decodeU64LE mv_kissat_cic_64k = 2018 ∧
      decodeLkmvBlob mv_kissat_cic_64k = some (kwPinBlob kissatWorkCap 20)) ∧
    (mv_kissat.length = 2018 ∧ decodeU64LE mv_kissat = 2018 ∧
      decodeLkmvBlob mv_kissat = some (kwPinBlob kissatWorkCap 20)) ∧
    (lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
      LkDefEqRel lkenvPinWit8K
        (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
          [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
           .app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatUnsatProgNat)),
           .app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat)),
           .lit (.natVal kissatWorkCap8K), .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []])
        (.lit (.natVal 20)) ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA kissatWorkCap8K 20 ∧
      ∃ budSub8 bud8,
        WFStd3CastB (fun k => k ≤ 8) budSub8 bud8
          (envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)
          ocKissat10 ∧
        ∀ (b0 b1 : ByteArray) (workCap : Nat) (h' : VExpr),
          HasTypeCastB (fun k => k ≤ 8) bud8
            (envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)
            ocKissat10 0 (fun _ => 0) [] h'
            (VExpr.apps (.const vNameNativeBinWp [])
              [vSymExpr kissatSymNat, vBAExpr (encodeBytes b0.data.toList),
               vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) →
          b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = kissatWorkCap8K) ∧
    (V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20) ∧
    (lkSfEnvPassesPins lkenvPinWit64K0 (kwPinSpecs kissatWorkCap 0) ∧
      LkDefEqRel lkenvPinWit64K0
        (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
          [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
           .app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatUnsatProgNat)),
           .app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat)),
           .lit (.natVal kissatWorkCap), .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []])
        (.lit (.natVal 0)) ∧
      ∃ budSub8 bud8,
        WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissat9ModeV ocKissat10 ∧
        ¬ IsDefEqCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0 (fun _ => 0) []
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat,
             trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []])
          (trNatLit 20) (.const vNameNat [])) := by
  have hFalseM : ∀ {as bs : List Ty}, SpecMono (fun (_ : Tup Val as) (_ : Mem 64)
      (_ : Post bs) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hIdM : ∀ {as : List Ty} {v : Tup Val [i64]},
      SpecMono (fun (_ : Tup Val as) (m : Mem 64) (K : Post [i64]) (_ : XPost) => K v m) :=
    fun _ _ _ _ _ _ h himp => himp _ _ h
  have hId32M : ∀ {as : List Ty} {v : Tup Val [i32]},
      SpecMono (fun (_ : Tup Val as) (m : Mem 64) (K : Post [i32]) (_ : XPost) => K v m) :=
    fun _ _ _ _ _ _ h himp => himp _ _ h
  have hEmptyNb4 : ∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_sf_nb_recognize_trigger"
        (fun (_ : Tup Val [i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_nb_cb_gates"
        (fun (_ : Tup Val [i64, i64, i64]) _ (_ : Post [i64]) _ => False) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body (0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False) := fun ro Γ Ψ hR hG =>
    lk_sf_v2_native_bin_cb_wp ro Γ Ψ hFalseM hFalseM hR hG _ ∅ _ _
      (by dsimp only [lkSfV2NativeBinCbSpec]; simp)
  have hEmptyMv : ∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_ro_recognize_wp_trigger"
        (fun (_ : Tup Val [i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_mode_v_cb_gates"
        (fun (_ : Tup Val [i64, i64, i64, i32]) _ (_ : Post [i64]) _ => False) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body (0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False) := fun ro Γ Ψ hR hG =>
    lk_sf_v2_mode_v_cb_wp ro Γ Ψ hFalseM hFalseM hR hG _ ∅ _ _
      (by dsimp only [lkSfModeVCbSpec]; simp)
  have hEmptyNb5 : ∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_sf_v2_nb5_recognize"
        (fun (_ : Tup Val [i64, i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_is_ba_mk_name"
        (fun (_ : Tup Val [i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_check_expr_std3"
        (fun (_ : Tup Val [i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_verify_env_pinned"
        (fun (_ : Tup Val [i64, i64, i64, i64]) m (K : Post [i32]) _ => K (0#32, ()) m) →
      Γ.Has "lk_sf_v2_nb5_check_proof"
        (fun (_ : Tup Val [i64, i64, i64, i64, i64]) _ (_ : Post [i32]) _ => False) →
      Γ.Has "lk_sf_v2_nb5_run_bin"
        (fun (_ : Tup Val [i64, i64, i64]) _ (_ : Post [i64]) _ => False) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body (0#64, 0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False) :=
    fun ro Γ Ψ hRc hBa hSt hPn hCh hRn =>
      lk_sf_v2_native_bin5_cb_miss_of_pin_fail ro Γ Ψ hFalseM hFalseM hFalseM hId32M hFalseM
        hFalseM hRc hBa hSt hPn hCh hRn (fun _ _ _ hk => ⟨rfl, hk⟩)
        (by dsimp only [lkSfV2NativeBin5CbSpec]; simp)
  have hEmptyAcc : ∀ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv),
      Γ.Has "lk_sf_v2_native_bin_cb"
        (fun (_ : Tup Val [i64, i64, i64, i64]) m (K : Post [i64]) _ => K (0#64, ()) m) →
      Γ.Has "lk_sf_v2_native_bin5_cb"
        (fun (_ : Tup Val [i64, i64, i64, i64, i64]) m (K : Post [i64]) _ => K (0#64, ()) m) →
      Γ.Has "lk_sf_v2_mode_v_cb"
        (fun (_ : Tup Val [i64, i64, i64, i64]) m (K : Post [i64]) _ => K (0#64, ()) m) →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body (0#64, 0#64, 0#64, 0#64, ()) ∅
        (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False) :=
    fun ro Γ Ψ h4 h5 hM =>
      lk_sf_v2_accel_cb_nb5_only_wp ro Γ Ψ hIdM hIdM hIdM h4 h5 hM
        (fun _ _ _ hk => ⟨rfl, hk⟩) (fun _ _ _ hk => ⟨rfl, hk⟩) (Hit5 := fun _ _ => False)
        (by dsimp only [lkSfV2AccelCbSpec]; simp)
  have hPos8K : ∃ budSub8 bud8,
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8
        (envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)
        ocKissat10 ∧
      ∀ (b0 b1 : ByteArray) (workCap : Nat) (h' : VExpr),
        HasTypeCastB (fun k => k ≤ 8) bud8
          (envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)
          ocKissat10 0 (fun _ => 0) [] h'
          (VExpr.apps (.const vNameNativeBinWp [])
            [vSymExpr kissatSymNat, vBAExpr (encodeBytes b0.data.toList),
             vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) →
        b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = kissatWorkCap8K := by
    obtain ⟨budSub8, bud8, _, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8
      (wfStd3CastB7_kissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)
    obtain ⟨hNat, hBa, hWp⟩ :=
      envKissat9_has_recs kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20 hBudLE
    have hSymT := hasTypeCastB_vSymExpr_9 kissatSymNat kissatUnsatProgNat kissatFuelNat
      kissatWorkCap8K 20 hBudLE
    exact ⟨budSub8, bud8, hwf8, fun b0 b1 workCap h' hPrf =>
      nativeBinWp_bytes_unique_of_wfStd3CastB hwf8 hNat hBa hWp
        (vSymExpr_closed0 kissatSymNat) hSymT hSymT hPrf⟩
  have hObs0 : ∃ budSub8 bud8,
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissat9ModeV ocKissat10 ∧
      ¬ IsDefEqCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0 (fun _ => 0) []
        (VExpr.apps (.const vNameEvalNativeBinRc [])
          [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat,
           trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []])
        (trNatLit 20) (.const vNameNat []) := by
    obtain ⟨budSub8, bud8, _, hBudLE, hwf8⟩ :=
      wfStd3CastB7_to_wfStd3CastB8 wfStd3CastB7_kissat9ModeV
    obtain ⟨hNat, hBa, hWp⟩ :=
      envKissat9_has_recs kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 hBudLE
    refine ⟨budSub8, bud8, hwf8, fun hEq20 => ?_⟩
    obtain ⟨hcl, huses, _, M, hM, _, _, hsemDF, h1c⟩ :=
      wfStd3CastB_model_exists_cast boundedHierarchy8 hwf8
    have hS20 := hEq20.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
      Model.CtxRel.nil
    have hDf0 : envKissat9ModeV.defeqs (vEvalBinDf 0) := by
      dsimp only [envKissat9ModeV, envKissat9Param, envKissat8Param, Spec.VEnv.addDefEq]
      exact Or.inl (Or.inr rfl)
    have hOkDf0 : bud8.okDefEq (vEvalBinDf 0) [] := hBudLE.2 _ _ (by
      dsimp only [budKissat9ModeV, budKissat9Param, budKissat8Param, budAddDefn]
      by_cases h : vEvalBinDf 0 = vBvSolveDf kissatSymNat
      · rw [ite_eq_left h]; trivial
      · rw [ite_eq_right h, ite_eq_left rfl]; trivial)
    have hS0 := hM.defeqs_ok (vEvalBinDf 0) [] hDf0 rfl hOkDf0
    have hSymT := hasTypeCastB_vSymExpr_9 kissatSymNat kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 0 hBudLE
    have hNatT0 : ∀ m : Nat, HasTypeCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0
        (fun _ => 0) [] (trNatLit m) (.const vNameNat []) := fun m => by
      induction m with
      | zero =>
        exact .constDF hNat.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
          (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.1
      | succ k ih =>
        exact .appDF (.constDF hNat.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
          (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.2.1) ih
    have hBaT : ∀ n : Nat, HasTypeCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0
        (fun _ => 0) [] (vBAExpr n) (.const vNameByteArray []) := fun n =>
      .appDF (.constDF hBa.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hBa.2.2.2.2.2.2.2.1) (hNatT0 n)
    have hU64Eq : IsDefEqCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0 (fun _ => 0) []
        (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
      have hEx := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud8)
        (env := envKissat9ModeV) (oneCtor := ocKissat10) (U := 0) (v := fun _ => 0) (Γ := [])
        (ls := []) hWp.2.2.2.1 rfl (fun _ h => (List.not_mem_nil h).elim)
        (by simpa using hWp.2.2.2.2.2.2.2.2.2.1)
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using hEx
    have hWCT : HasTypeCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0 (fun _ => 0) []
        (trNatLit kissatWorkCap) (.const vNameUInt64W []) :=
      .defeq (u := .succ .zero) (by simp [VLevel.eval]) (.symm hU64Eq) (hNatT0 kissatWorkCap)
    have hCtorT : HasTypeCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0 (fun _ => 0) []
        (.const vNameNativeBinWpCtor [])
        (VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat,
           trNatLit kissatWorkCap]) := by
      have hC := IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := bud8)
        (env := envKissat9ModeV) (oneCtor := ocKissat10) (U := 0) (v := fun _ => 0) (Γ := [])
        hWp.2.2.2.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hWp.2.2.2.2.2.2.2.2.2.2.2.1
      have hInst : (VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat,
           trNatLit kissatWorkCap]).instL [] =
          VExpr.apps (.const vNameNativeBinWp [])
            [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat,
             trNatLit kissatWorkCap] := by
        simp [VExpr.apps, VExpr.instL, vSymExpr_instL, vBAExpr_instL,
          UnivKissatGEnvEnv.trNatLit_instL]
      dsimp only at hC; rw [hInst] at hC; exact hC
    have h0Mem := hSymT.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
      Model.CtxRel.nil
    have h1Mem := (hBaT kissatUnsatProgNat).sound hcl huses hM hsemDF h1c
      (fun _ h => (List.not_mem_nil h).elim) Model.CtxRel.nil
    have h2Mem := (hBaT kissatFuelNat).sound hcl huses hM hsemDF h1c
      (fun _ h => (List.not_mem_nil h).elim) Model.CtxRel.nil
    have h3Mem := hWCT.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
      Model.CtxRel.nil
    have h4Mem := hCtorT.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
      Model.CtxRel.nil
    let v0 : Nat → Nat := fun _ => 0
    let tele5 : List VExpr :=
      [.const vNameString [], .const vNameByteArray [], .const vNameByteArray [],
       .const vNameUInt64W [],
       VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]]
    have hTy5 : evalExpr boundedHierarchy8 M v0 [] (vEvalBinDf 0).type =
        curriedPi boundedHierarchy8 M v0 [] tele5 (fun _ => M.val vNameUInt64W []) := by
      have h1 : (vEvalBinDf 0).type = VExpr.foralls tele5 (.const vNameUInt64W []) := rfl
      rw [h1, evalExpr_foralls]; rfl
    let args5 : List boundedHierarchy8.Val :=
      [ evalExpr boundedHierarchy8 M v0 [] (vSymExpr kissatSymNat)
      , evalExpr boundedHierarchy8 M v0 [] (vBAExpr kissatUnsatProgNat)
      , evalExpr boundedHierarchy8 M v0 [] (vBAExpr kissatFuelNat)
      , evalExpr boundedHierarchy8 M v0 [] (trNatLit kissatWorkCap)
      , evalExpr boundedHierarchy8 M v0 [] (.const vNameNativeBinWpCtor []) ]
    have hT5 : TeleRel boundedHierarchy8 M v0 [] [] tele5 args5 args5 := by
      refine .cons rfl h0Mem.2.1 (h0Mem.2.1.sEq_refl (h0Mem.2.1.sEq_mem_left h0Mem.2.2.1))
        (.cons rfl h1Mem.2.1 (h1Mem.2.1.sEq_refl (h1Mem.2.1.sEq_mem_left h1Mem.2.2.1))
          (.cons rfl h2Mem.2.1 (h2Mem.2.1.sEq_refl (h2Mem.2.1.sEq_mem_left h2Mem.2.2.1))
            (.cons rfl h3Mem.2.1 (h3Mem.2.1.sEq_refl (h3Mem.2.1.sEq_mem_left h3Mem.2.2.1))
              (.cons rfl ?_ ?_ .nil))))
      · simpa [VExpr.apps, evalExpr] using h4Mem.2.1
      · simpa [VExpr.apps, evalExpr] using
          h4Mem.2.1.sEq_refl (h4Mem.2.1.sEq_mem_left h4Mem.2.2.1)
    have hRes := foldApps_sEq_curriedPi (hTy5 ▸ hS0.1) (hTy5 ▸ hS0.2) hT5
    have hU64EqM : M.val vNameUInt64W [] = M.val vNameNat [] := by
      have hD := (hM.defeqs_ok vUInt64DfW [] hWp.2.2.2.1 rfl hWp.2.2.2.2.2.2.2.2.2.1).2
      simp only [vUInt64DfW, evalExpr, VLevel.eval,
        evalSort_inBound boundedHierarchy8 boundedHierarchy8.inBound_one, List.map_nil] at hD
      exact (boundedHierarchy8.sEq_USetoid.mp hD).2
    have hEq0 : boundedHierarchy8.sEq (M.val vNameNat [])
        (evalExpr boundedHierarchy8 M v0 []
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat,
             trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []]))
        (evalExpr boundedHierarchy8 M v0 [] (trNatLit 0)) := by
      have hR := hRes.2
      rw [hU64EqM] at hR
      simp only [args5, foldApps, List.foldl, vEvalBinDf, vEvalBinVal, VExpr.apps, evalExpr,
        List.map_nil, trNatLit, vNatZero] at hR ⊢
      rw [boundedHierarchy8.rawApp_rawLam (by
            simpa [evalExpr] using h0Mem.2.1.sEq_mem_left h0Mem.2.2.1),
        boundedHierarchy8.rawApp_rawLam (by
            simpa [evalExpr] using h1Mem.2.1.sEq_mem_left h1Mem.2.2.1),
        boundedHierarchy8.rawApp_rawLam (by
            simpa [evalExpr] using h2Mem.2.1.sEq_mem_left h2Mem.2.2.1),
        boundedHierarchy8.rawApp_rawLam (by
            simpa [evalExpr] using h3Mem.2.1.sEq_mem_left h3Mem.2.2.1),
        boundedHierarchy8.rawApp_rawLam (by
            simpa [VExpr.apps, evalExpr] using h4Mem.2.1.sEq_mem_left h4Mem.2.2.1)] at hR
      exact hR
    have hNatS := hS20.2.1
    simp only [evalExpr, List.map_nil] at hNatS
    have h0Eq20 : boundedHierarchy8.sEq (M.val vNameNat [])
        (evalExpr boundedHierarchy8 M v0 [] (trNatLit 0))
        (evalExpr boundedHierarchy8 M v0 [] (trNatLit 20)) :=
      hNatS.sEq_trans (hNatS.sEq_symm hEq0) (by simpa [evalExpr] using hS20.2.2.1)
    have hContr : (0 : Nat) = 20 := trNatLit_inj_of_envModel hM hNat h0Eq20
    cases hContr
  exact ⟨not_lkSfEnvPassesPins_empty _, not_lkSfEnvPassesPins_empty _,
    hEmptyNb4, hEmptyMv, hEmptyNb5, hEmptyAcc,
    mv_kissat_cic_decode_exact, mv_kissat_cic_64k_decode_exact, mv_kissat_decode_exact,
    ⟨witPinEnv_passes kissatWorkCap8K 20,
     v2Nb5_evalNativeBinRc_lkDefEqRel (witPinEnv_passes kissatWorkCap8K 20) _ _ _ _ _,
     bvSolve_kissatUnsat_alignedSlabIndep_20, hPos8K⟩,
    ⟨nv_v2Nb5EnvPinnedFaithfulB8_kissat, bvSolve_kissatUnsat_evalNativeBinRc_20⟩,
    ⟨witPinEnv_passes kissatWorkCap 0,
     v2Nb5_evalNativeBinRc_lkDefEqRel (witPinEnv_passes kissatWorkCap 0) _ _ _ _ _,
     hObs0⟩⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV2PinDyn_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 lkenvPinWit8K
#assert_std3 lkenvPinWit64K0
#assert_std3 nv_univV2PinDyn_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness
