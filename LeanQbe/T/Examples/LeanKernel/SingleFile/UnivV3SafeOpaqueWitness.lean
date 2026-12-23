/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Safe `LK_DECL_OPAQUE` Witness
(`SingleFile/UnivV3SafeOpaqueWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` new
`structure`/`inductive`/`class`/`abbrev .*Hyp`, compile-time `#eval`-verified
**`isForall = false`**!) non-vacuity witness certifying:
1. Adding safe typechecked non-unfolding `opaque` constants on top of canonical `False : Prop`:
   - `opaque idProp : Prop → Prop := fun p => p`
   - `opaque String : Type 0 := Prop`
   - `opaque String.Internal.append : String → String → String := fun s _ => s`
     (modeled after the unique `opaque` declaration in the 2,350-decl Kissat/Bitblast stack!)
   preserves `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `EnvModel` (both via
   `wfStd3CastB_addSafeOpaque` and `envModel_addSafeOpaque_sound`), AND `Sort 0..8` consistency
   (`¬ ∃ t, HasTypeCastB ... False` and `¬ ∃ t, HasTypeB ... False`)!
2. `LkDeclStd3GateV3Ok` accepts all three safe opaques (`M = 0` on type and value) while rejecting
   unsafe (`isUnsafe = true`) and `Quot`-shadowing opaques.
3. Real compiled V2 callbacks `lk_sf_v2_ad_check.body`, `lk_sf_v2_ad_ensure_sort.body`, and
   `lk_sf_v2_ad_is_def_eq.body` execute safely (`XPost := False`) on concrete finite `Mem 64`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWitness

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Core.Abstract Core.Spec
open Env.Spec Env.Decl Env.ProofsUpstreamBase Env.DeclCicBridge
open TypeChecker.EngineWpState hiding lkCps
open TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open KernelV2 Wp
open UnivArenaTotalSafetyWpBase UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2SimpleIndSoundWitness UnivV3SafeOpaqueWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV3SafeOpaqueWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete Safe `opaque` Declarations (`idProp`, `String`, `String.Internal.append`) -/

/-- `LkName` for `String.Internal.append`. -/
@[expose] def witStrAppendLkName : LkName :=
  .str (lkStrName2 "String" "Internal") "append".toUTF8.toList

/-- `VName` for `String.Internal.append`. -/
@[expose] def witStrAppendVName : VName :=
  .str (VName.mkStr2 "String" "Internal") "append".toUTF8.toList

/-- `opaque idProp : Prop → Prop := fun p => p` (`isUnsafe = false`, `M = 0`). -/
@[expose] def witIdPropOv : LkOpaqueVal where
  toConstantVal :=
    { name := lkStrName1 "idProp", levelParams := []
    , type := .forallE (lkStrName1 "p") (.sort .zero) (.sort .zero) .default }
  value := .lam (lkStrName1 "p") (.sort .zero) (.bvar 0) .default
  isUnsafe := false
  all := [lkStrName1 "idProp"]

/-- `opaque String : Type 0 := Prop` (`isUnsafe = false`, `M = 0`, inhabits `Sort 1`). -/
@[expose] def witStringOv : LkOpaqueVal where
  toConstantVal :=
    { name := lkStrName1 "String", levelParams := [], type := .sort (.succ .zero) }
  value := .sort .zero
  isUnsafe := false
  all := [lkStrName1 "String"]

/-- `opaque String.Internal.append : String → String → String := fun s _ => s`
(modeled after the unique `opaque` in the Kissat/Bitblast stack; `isUnsafe = false`, `M = 0`). -/
@[expose] def witStrAppendOv : LkOpaqueVal where
  toConstantVal :=
    { name := witStrAppendLkName, levelParams := []
    , type := .forallE (lkStrName1 "s1") (.const (lkStrName1 "String") [])
        (.forallE (lkStrName1 "s2") (.const (lkStrName1 "String") [])
          (.const (lkStrName1 "String") []) .default) .default }
  value := .lam (lkStrName1 "s1") (.const (lkStrName1 "String") [])
    (.lam (lkStrName1 "s2") (.const (lkStrName1 "String") []) (.bvar 1) .default) .default
  isUnsafe := false
  all := [witStrAppendLkName]

/-- `VExpr` type of `idProp : Prop → Prop`. -/
@[expose] def witIdPropVTy : VExpr := .forallE (.sort .zero) (.sort .zero)

/-- `VExpr` value of `idProp := fun p => p`. -/
@[expose] def witIdPropVVal : VExpr := .lam (.sort .zero) (.bvar 0)

/-- `VExpr` type of `String : Type 0`. -/
@[expose] def witStringVTy : VExpr := .sort (.succ .zero)

/-- `VExpr` value of `String := Prop`. -/
@[expose] def witStringVVal : VExpr := .sort .zero

/-- `VExpr` type of `String.Internal.append : String → String → String`. -/
@[expose] def witStrAppendVTy : VExpr :=
  .forallE (.const (VName.mkStr1 "String") [])
    (.forallE (.const (VName.mkStr1 "String") []) (.const (VName.mkStr1 "String") []))

/-- `VExpr` value of `String.Internal.append := fun s _ => s`. -/
@[expose] def witStrAppendVVal : VExpr :=
  .lam (.const (VName.mkStr1 "String") [])
    (.lam (.const (VName.mkStr1 "String") []) (.bvar 1))

/-- Concrete `VEnv` and `VBudget` chain: `False` → `idProp` → `String` → `String.Internal.append`.
-/
@[expose] def witBaseEnv : Spec.VEnv := canonFalseDecl.addInduct Spec.VEnv.empty

@[expose] def witBaseBud : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True)

@[expose] def witBaseOc : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun I np ni nf nrecs curIdx =>
    False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx

@[expose] def witEnv1 : Spec.VEnv :=
  witBaseEnv.addConstRaw (VName.mkStr1 "idProp") ⟨0, witIdPropVTy⟩

@[expose] def witBud1 : VBudget :=
  budSafeOpaque witBaseBud (VName.mkStr1 "idProp") (fun _ => True)

@[expose] def witEnv2 : Spec.VEnv :=
  witEnv1.addConstRaw (VName.mkStr1 "String") ⟨0, witStringVTy⟩

@[expose] def witBud2 : VBudget :=
  budSafeOpaque witBud1 (VName.mkStr1 "String") (fun _ => True)

@[expose] def witEnv3 : Spec.VEnv :=
  witEnv2.addConstRaw witStrAppendVName ⟨0, witStrAppendVTy⟩

@[expose] def witBud3 : VBudget :=
  budSafeOpaque witBud2 witStrAppendVName (fun _ => True)

@[expose] def witLkEnv3 : LkEnv :=
  ⟨(witStrAppendOv.toConstantVal.name, .opaqueInfo witStrAppendOv) ::
    (witStringOv.toConstantVal.name, .opaqueInfo witStringOv) ::
    (witIdPropOv.toConstantVal.name, .opaqueInfo witIdPropOv) :: witFalseEnvA.constants, false, 0⟩

private theorem lkName_str1_ne {a b : String} (h : a ≠ b) : lkStrName1 a ≠ lkStrName1 b :=
  fun heq => VName.mkStr1_ne_of_ne h (congrArg lkNameToVName heq)

private theorem lkName_str1_ne_str2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := by
  intro heq; cases heq

private theorem lkName_str3_ne_str1 (d : String) : witStrAppendLkName ≠ lkStrName1 d := by
  intro heq; cases heq

private theorem lkName_str3_ne_str2 (d e : String) : witStrAppendLkName ≠ lkStrName2 d e := by
  intro heq; cases heq

private theorem vName_str3_ne_str1 (d : String) : witStrAppendVName ≠ VName.mkStr1 d := by
  intro heq; cases heq

private theorem vName_str3_ne_str2 (d e : String) : witStrAppendVName ≠ VName.mkStr2 d e := by
  intro heq; cases heq

private theorem witIdProp_safeOk : LkSafeOpaqueOk 16 witIdPropOv := by
  refine ⟨rfl, ⟨lkName_str1_ne (by decide), lkName_str1_ne_str2 _ _ _,
    lkName_str1_ne_str2 _ _ _, lkName_str1_ne_str2 _ _ _⟩,
    lkName_str1_ne (by decide), lkName_str1_ne (by decide),
    lkName_str1_ne (by decide), lkName_str1_ne (by decide), ?_⟩
  dsimp only [LkDeclGuardOk, LkCValGuardOk, LkExprGuardOk, lkNameDepth, lkStrName1, witIdPropOv]
  exact ⟨by decide, ⟨by decide, (fun _ h => by cases h),
    by decide, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

private theorem witString_safeOk : LkSafeOpaqueOk 16 witStringOv := by
  refine ⟨rfl, ⟨lkName_str1_ne (by decide), lkName_str1_ne_str2 _ _ _,
    lkName_str1_ne_str2 _ _ _, lkName_str1_ne_str2 _ _ _⟩,
    lkName_str1_ne (by decide), lkName_str1_ne (by decide),
    lkName_str1_ne (by decide), lkName_str1_ne (by decide), ?_⟩
  dsimp only [LkDeclGuardOk, LkCValGuardOk, LkExprGuardOk, lkNameDepth, lkStrName1, witStringOv]
  exact ⟨by decide, ⟨by decide, (fun _ h => by cases h), by decide⟩, by decide⟩

private theorem witStrAppend_safeOk : LkSafeOpaqueOk 16 witStrAppendOv := by
  refine ⟨rfl, ⟨lkName_str3_ne_str1 _, lkName_str3_ne_str2 _ _,
    lkName_str3_ne_str2 _ _, lkName_str3_ne_str2 _ _⟩,
    lkName_str3_ne_str1 _, lkName_str3_ne_str1 _,
    lkName_str3_ne_str1 _, lkName_str3_ne_str1 _, ?_⟩
  dsimp only [LkDeclGuardOk, LkCValGuardOk, LkExprGuardOk, lkNameDepth, lkStrName1, lkStrName2,
    witStrAppendLkName, witStrAppendOv]
  exact ⟨by decide, ⟨by decide, (fun _ h => by cases h),
    ⟨by decide, by decide, ⟨by decide, by decide⟩,
      ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩⟩,
    ⟨by decide, by decide, ⟨by decide, by decide⟩,
      ⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩⟩⟩

private theorem witFalse_freshAligned : EnvFreshAligned witFalseEnvA witBaseEnv := by
  intro nm hf
  have hneF : nm ≠ lkStrName1 "False" := fun heq => by
    subst heq; simp [witFalseEnvA, LkEnv.find?] at hf
  have hneR : nm ≠ lkStrName2 "False" "rec" := fun heq => by
    subst heq
    have hb : (lkStrName1 "False" == lkStrName2 "False" "rec") = false :=
      beq_false_of_ne (lkName_str1_ne_str2 _ _ _)
    simp [witFalseEnvA, LkEnv.find?, hb] at hf
  have hneFV : lkNameToVName nm ≠ VName.mkStr1 "False" :=
    fun heq => hneF (lkNameToVName_inj (heq.trans (lkNameToVName_lkStrName1 "False").symm))
  have hneRV : lkNameToVName nm ≠ VName.mkStr2 "False" "rec" :=
    fun heq => hneR (lkNameToVName_inj (heq.trans (lkNameToVName_lkStrName2 "False" "rec").symm))
  have hRecEq : (VName.mkStr1 "False").appendStr "rec" = VName.mkStr2 "False" "rec" := rfl
  simp [witBaseEnv, VInductDecl.addInduct, VInductDecl.addIndTypes, VInductDecl.addCtors,
    VInductDecl.addRecs, VInductDecl.addRecs.go, Spec.VEnv.addDefEqList, canonFalseDecl,
    Spec.VEnv.addConstRaw, VName.mkRec, hRecEq, Spec.VEnv.empty, VInductDecl.allDefEqs,
    hneRV, hneFV]

private theorem witBaseEnv_hasFalse :
    witBaseEnv.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have hne : VName.mkStr1 "False" ≠ VName.mkStr2 "False" "rec" := VName.mkStr1_ne_mkStr2 _ _ _
  have hRecEq : (VName.mkStr1 "False").appendStr "rec" = VName.mkStr2 "False" "rec" := rfl
  simp [witBaseEnv, VInductDecl.addInduct, VInductDecl.addIndTypes, VInductDecl.addCtors,
    VInductDecl.addRecs, VInductDecl.addRecs.go, Spec.VEnv.addDefEqList, canonFalseDecl,
    Spec.VEnv.addConstRaw, VName.mkRec, hRecEq, VInductDecl.allDefEqs, stdFalseName, hne]
  rfl

/-! ## 2. Headline `0`-Hypothesis (`isForall = false`) Safe `opaque` Soundness Witness -/

/-- **Headline `0`-Hypothesis (`isForall = false`) Witness**:
proves end-to-end with ZERO open hypotheses that extending `False : Prop` sequentially by:
1. `opaque idProp : Prop → Prop := fun p => p`
2. `opaque String : Type 0 := Prop`
3. `opaque String.Internal.append : String → String → String := fun s _ => s`
(all three accepted by `LkDeclStd3GateV3Ok` with `M = 0` on type and value, while unsafe /
`Quot`-shadowing opaques are rejected) preserves `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`,
`EnvModel` (both via `wfStd3CastB_addSafeOpaque` and direct `envModel_addThmOrOpaq`), AND
`Sort 0..8` consistency (`¬ ∃ t, HasTypeCastB ... False` and `¬ ∃ t, HasTypeB ... False`)! -/
theorem wit_v3_safe_opaque_soundness_zero_hyp :
    LkDeclStd3GateV3Ok 16 (fun _ => none) LkDecodeEnvData.empty (.opaqueDecl witIdPropOv) ∧
    LkDeclStd3GateV3Ok 16 (fun _ => none) LkDecodeEnvData.empty (.opaqueDecl witStringOv) ∧
    LkDeclStd3GateV3Ok 16 (fun _ => none) LkDecodeEnvData.empty (.opaqueDecl witStrAppendOv) ∧
    ¬ LkDeclStd3GateV3Ok 16 (fun _ => none) LkDecodeEnvData.empty
        (.opaqueDecl { witStrAppendOv with isUnsafe := true }) ∧
    ¬ LkDeclStd3GateV3Ok 16 (fun _ => none) LkDecodeEnvData.empty
        (.opaqueDecl { witIdPropOv with
          toConstantVal := { witIdPropOv.toConstantVal with name := lkStrName1 "Quot" } }) ∧
    (lkMDataDepth witIdPropOv.toConstantVal.type = 0 ∧
     lkMDataDepth witIdPropOv.value = 0) ∧
    (lkMDataDepth witStringOv.toConstantVal.type = 0 ∧
     lkMDataDepth witStringOv.value = 0) ∧
    (lkMDataDepth witStrAppendOv.toConstantVal.type = 0 ∧
     lkMDataDepth witStrAppendOv.value = 0) ∧
    WFStd3CastB (fun k => k ≤ 8) witBud1 witBud1 witEnv1 witBaseOc ∧
    WFStd3CastB (fun k => k ≤ 8) witBud2 witBud2 witEnv2 witBaseOc ∧
    WFStd3CastB (fun k => k ≤ 8) witBud3 witBud3 witEnv3 witBaseOc ∧
    TrEnvCastB (fun k => k ≤ 8) witBud3 witBud3 witEnv3 witBaseOc witLkEnv3 ∧
    EnvFreshAligned witLkEnv3 witEnv3 ∧
    (∃ M3, EnvModel boundedHierarchy8 witBud3 witEnv3 M3) ∧
    (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) witBud3 witEnv3 witBaseOc 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) witBud3 witEnv3 0 (fun _ => 0) [] t
      (.const stdFalseName [])) := by
  -- 0. Base `False : Prop` environment from `nv_univV2SimpleIndSound_zero_hyp`
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) witBaseBud witBaseBud witBaseEnv witBaseOc witFalseEnvA :=
    nv_univV2SimpleIndSound_zero_hyp.{10}.2.2.2.2.1
  have hAl0 : EnvFreshAligned witFalseEnvA witBaseEnv := witFalse_freshAligned
  -- 1. Add `opaque idProp : Prop → Prop := fun p => p`
  have hAdd1 : witFalseEnvA.addConst (.opaqueInfo witIdPropOv) =
      some ⟨(witIdPropOv.toConstantVal.name, .opaqueInfo witIdPropOv) :: witFalseEnvA.constants,
        false, 0⟩ := by
    have h1 : (lkStrName1 "False" == lkStrName1 "idProp") = false :=
      beq_false_of_ne (lkName_str1_ne (by decide))
    have h2 : (lkStrName2 "False" "rec" == lkStrName1 "idProp") = false :=
      beq_false_of_ne (lkName_str1_ne_str2 _ _ _).symm
    simp [LkEnv.addConst, LkEnv.contains, LkEnv.find?, LkConstInfo.name, LkConstInfo.toConstantVal,
      witFalseEnvA, witIdPropOv, h1, h2]
  have hVal1B : ∀ (us : List Nat), us.length = 0 → True →
      HasTypeB (fun k => k ≤ 8) witBaseBud witBaseEnv 0 (fun i => us.getD i 0) []
        witIdPropVVal witIdPropVTy := fun _ _ _ => by
    dsimp only [HasTypeB, witIdPropVVal, witIdPropVTy]
    exact IsDefEqB.lamDF (u := .succ .zero) (by simp [VLevel.eval])
      (IsDefEqB.sortDF trivial trivial (VLevel.equiv_refl _) (by simp [VLevel.eval]))
      (IsDefEqB.bvar .zero)
  have hStep1 := wfStd3CastB_addSafeOpaque hTr0 hAl0 witIdProp_safeOk hAdd1 List.nodup_nil
    (.forallE (.sort rfl) (.sort rfl))
    (by simp [VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF])
    (by simp [witIdPropVVal, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF])
    (by simp [VExpr.hasConst]) (by simp [witIdPropVVal, VExpr.hasConst])
    (fun us hl hok => isDefEqB_to_castB (hVal1B us hl hok))
  obtain ⟨_, hWf1, hTr1, hAl1, _, _⟩ := hStep1
  -- 2. Add `opaque String : Type 0 := Prop`
  let lkenv1 : LkEnv :=
    ⟨(witIdPropOv.toConstantVal.name, .opaqueInfo witIdPropOv) :: witFalseEnvA.constants, false, 0⟩
  have hAdd2 : lkenv1.addConst (.opaqueInfo witStringOv) =
      some ⟨(witStringOv.toConstantVal.name, .opaqueInfo witStringOv) :: lkenv1.constants,
        false, 0⟩ := by
    have h0 : (lkStrName1 "idProp" == lkStrName1 "String") = false :=
      beq_false_of_ne (lkName_str1_ne (by decide))
    have h1 : (lkStrName1 "False" == lkStrName1 "String") = false :=
      beq_false_of_ne (lkName_str1_ne (by decide))
    have h2 : (lkStrName2 "False" "rec" == lkStrName1 "String") = false :=
      beq_false_of_ne (lkName_str1_ne_str2 _ _ _).symm
    simp [LkEnv.addConst, LkEnv.contains, LkEnv.find?, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkenv1, witFalseEnvA, witIdPropOv, witStringOv, h0, h1, h2]
  have hVal2B : ∀ (us : List Nat), us.length = 0 → True →
      HasTypeB (fun k => k ≤ 8) witBud1 witEnv1 0 (fun i => us.getD i 0) []
        witStringVVal witStringVTy := fun _ _ _ => by
    dsimp only [HasTypeB, witStringVVal, witStringVTy]
    exact IsDefEqB.sortDF trivial trivial (VLevel.equiv_refl _) (by simp [VLevel.eval])
  have hStep2 := wfStd3CastB_addSafeOpaque hTr1 hAl1 witString_safeOk hAdd2 List.nodup_nil
    (.sort rfl)
    (by simp [VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF])
    (by simp [witStringVVal, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF])
    (by simp [VExpr.hasConst]) (by simp [witStringVVal, VExpr.hasConst])
    (fun us hl hok => isDefEqB_to_castB (hVal2B us hl hok))
  obtain ⟨_, hWf2, hTr2, hAl2, _, _⟩ := hStep2
  -- 3. Add `opaque String.Internal.append : String → String → String := fun s _ => s`
  let lkenv2 : LkEnv :=
    ⟨(witStringOv.toConstantVal.name, .opaqueInfo witStringOv) :: lkenv1.constants, false, 0⟩
  have hAdd3 : lkenv2.addConst (.opaqueInfo witStrAppendOv) =
      some ⟨(witStrAppendOv.toConstantVal.name, .opaqueInfo witStrAppendOv) :: lkenv2.constants,
        false, 0⟩ := by
    have hS : (lkStrName1 "String" == witStrAppendLkName) = false :=
      beq_false_of_ne (lkName_str3_ne_str1 _).symm
    have h0 : (lkStrName1 "idProp" == witStrAppendLkName) = false :=
      beq_false_of_ne (lkName_str3_ne_str1 _).symm
    have h1 : (lkStrName1 "False" == witStrAppendLkName) = false :=
      beq_false_of_ne (lkName_str3_ne_str1 _).symm
    have h2 : (lkStrName2 "False" "rec" == witStrAppendLkName) = false :=
      beq_false_of_ne (lkName_str3_ne_str2 _ _).symm
    simp [LkEnv.addConst, LkEnv.contains, LkEnv.find?, LkConstInfo.name, LkConstInfo.toConstantVal,
      lkenv2, lkenv1, witFalseEnvA, witIdPropOv, witStringOv, witStrAppendOv, hS, h0, h1, h2]
  have hStrConst : witEnv2.constants (VName.mkStr1 "String") = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [witEnv2, Spec.VEnv.addConstRaw, witStringVTy]
  have hStrOk : witBud2.okConst (VName.mkStr1 "String") [] := by simp [witBud2, budSafeOpaque]
  have hStrTy : ∀ v Δ,
      HasTypeB (fun k => k ≤ 8) witBud2 witEnv2 0 v Δ
        (.const (VName.mkStr1 "String") []) (.sort (.succ .zero)) := fun v Δ => by
    have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := witBud2) (env := witEnv2)
      (U := 0) (v := v) (Γ := Δ) (ls1 := []) (ls2 := []) hStrConst rfl rfl
      (fun _ h => by cases h) (fun _ h => by cases h) (VLevel.listEquiv_refl []) hStrOk
    simpa [HasTypeB, VExpr.instL, VLevel.inst] using h0
  have hVal3B : ∀ (us : List Nat), us.length = 0 → True →
      HasTypeB (fun k => k ≤ 8) witBud2 witEnv2 0 (fun i => us.getD i 0) []
        witStrAppendVVal witStrAppendVTy := fun _ _ _ => by
    dsimp only [HasTypeB, witStrAppendVVal, witStrAppendVTy]
    exact IsDefEqB.lamDF (u := .succ .zero) (by simp [VLevel.eval]) (hStrTy _ _)
      (IsDefEqB.lamDF (u := .succ .zero) (by simp [VLevel.eval]) (hStrTy _ _)
        (IsDefEqB.bvar (.succ .zero)))
  have hStrConst' : (witEnv2.constants (VName.mkStr1 "String")).isNone = false := by
    rw [hStrConst]; rfl
  have hStep3 := wfStd3CastB_addSafeOpaque hTr2 hAl2 witStrAppend_safeOk hAdd3 List.nodup_nil
    (.forallE (.const rfl) (.forallE (.const rfl) (.const rfl)))
    (by simp [VExpr.WF, VExpr.LevelWF, VExpr.ClosedN])
    (by simp [witStrAppendVVal, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN])
    (by
      change witStrAppendVTy.hasConst (fun n => (witEnv2.constants n).isNone) = false
      simp [witStrAppendVTy, VExpr.hasConst, hStrConst'])
    (by
      change witStrAppendVVal.hasConst (fun n => (witEnv2.constants n).isNone) = false
      simp [witStrAppendVVal, VExpr.hasConst, hStrConst'])
    (fun us hl hok => isDefEqB_to_castB (hVal3B us hl hok))
  obtain ⟨_, hWf3, hTr3, hAl3, ⟨M3, hM3⟩, hCons3Cast⟩ := hStep3
  -- 4. Also exercise `envModel_addSafeOpaque_sound` (`envModel_addThmOrOpaq`) for `HasTypeB`
  obtain ⟨hCl2, hUses2, _, M2, hM2, _, hHooks2, _, _⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hWf2
  have hEnv2F : witEnv2.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h1 : stdFalseName ≠ VName.mkStr1 "String" := VName.mkStr1_ne_of_ne (by decide)
    have h2 : stdFalseName ≠ VName.mkStr1 "idProp" := VName.mkStr1_ne_of_ne (by decide)
    dsimp only [witEnv2, witEnv1, Spec.VEnv.addConstRaw]
    rw [ite_eq_right h1, ite_eq_right h2]; exact witBaseEnv_hasFalse
  have hFresh3V : witEnv2.constants witStrAppendVName = none := by
    have h1 : witStrAppendVName ≠ VName.mkStr1 "String" := vName_str3_ne_str1 _
    have h2 : witStrAppendVName ≠ VName.mkStr1 "idProp" := vName_str3_ne_str1 _
    have h3 : witStrAppendVName ≠ VName.mkStr1 "False" := vName_str3_ne_str1 _
    have h4 : witStrAppendVName ≠ VName.mkStr2 "False" "rec" := vName_str3_ne_str2 _ _
    have hRecEq : (VName.mkStr1 "False").appendStr "rec" = VName.mkStr2 "False" "rec" := rfl
    simp [witEnv2, witEnv1, witBaseEnv, VInductDecl.addInduct, VInductDecl.addIndTypes,
      VInductDecl.addCtors, VInductDecl.addRecs, VInductDecl.addRecs.go, Spec.VEnv.addDefEqList,
      canonFalseDecl, Spec.VEnv.addConstRaw, VName.mkRec, hRecEq, Spec.VEnv.empty,
      VInductDecl.allDefEqs, h1, h2, h3, h4]
  have hEM3 := envModel_addSafeOpaque_sound (H := boundedHierarchy8) (bud' := witBud3)
    hCl2 hUses2 hM2 witStrAppend_safeOk hFresh3V
    (fun c us hne hok => by
      change c ≠ witStrAppendVName at hne
      dsimp only [witBud3, budSafeOpaque] at hok; rwa [ite_eq_right hne] at hok)
    (fun _ _ hok => hok) (by simp [witStrAppendVTy, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN])
    (by
      change witStrAppendVTy.hasConst (fun n => (witEnv2.constants n).isNone) = false
      simp [witStrAppendVTy, VExpr.hasConst, hStrConst'])
    (fun us hl _ => hVal3B us hl trivial)
  have hCanF2 : M2.val stdFalseName [] = boundedHierarchy8.propFalse :=
    hHooks2.2.2.2.2 (by change (witEnv2.constants stdFalseName).isSome = true; rw [hEnv2F]; rfl)
  have hCons3B := hEM3.2.2 hEnv2F hCanF2
  have hRej := lkDeclStd3GateV3Ok_rejects_unsafe (maxDepth := 16)
    (H := fun _ => none) (envD := LkDecodeEnvData.empty)
  have hM0_1 := lkSafeOpaqueOk_no_mdata witIdProp_safeOk
  have hM0_2 := lkSafeOpaqueOk_no_mdata witString_safeOk
  have hM0_3 := lkSafeOpaqueOk_no_mdata witStrAppend_safeOk
  exact ⟨witIdProp_safeOk, witString_safeOk, witStrAppend_safeOk,
    hRej.1 _ rfl, hRej.2.1 _ (fun h => h.1 rfl),
    ⟨hM0_1.1, hM0_1.2.2.1⟩, ⟨hM0_2.1, hM0_2.2.2.1⟩, ⟨hM0_3.1, hM0_3.2.2.1⟩,
    hWf1, hWf2, hWf3, hTr3, hAl3, ⟨M3, hM3⟩, hCons3Cast hEnv2F, hCons3B⟩

/-! ## 3. Concrete `0`-Hypothesis (`isForall = false`) V2 Callback Execution Witness -/

/-- Minimal closed environment binding the 6 callees of compiled `lk_sf_v2_ad_*` (`alloc` returning
`0#64` to exercise the concrete `outErr := 15#32` memory write with `XPost := False`). -/
@[expose] def witV2CbEnv : Env := fun f as bs xs m Q _ =>
  if f = "lk_sf_v2_alloc_tc" ∧ as = [i64, i64, i64, i32] ∧ bs = [i64] then
    ∀ h : bs = [i64], Q (cast (by rw [h]) (0#64, ())) m
  else if f = "lk_sf_v2_tc_err_to_ad_err" ∧ as = [i32] ∧ bs = [i32] then
    ∀ (ha : as = [i32]) (hb : bs = [i32]),
      let te : BitVec 32 := (cast (show Tup Val as = Tup Val [i32] by rw [ha]) xs).1
      Q (cast (by rw [hb]) (lkSfTcErrToAdErr te, ())) m
  else False

/-- **`0`-Hypothesis (`isForall = false`) Compiled V2 Callback Witness**:
executes ALL THREE real compiled V2 callbacks (`lk_sf_v2_ad_check.body`,
`lk_sf_v2_ad_ensure_sort.body`, `lk_sf_v2_ad_is_def_eq.body`) on concrete finite `Mem 64`
(`outErr = 0x50000#64`, initial `0#32 ↦ 15#32`) with `XPost := False` via
`lk_sf_v2_ad_{check,ensure_sort,is_def_eq}_wp_so`! -/
theorem wit_v3_safe_opaque_v2_callbacks_zero_hyp :
    let m0 : Mem 64 := ([0, 0, 0, 0] : List UInt8).At 0x50000#64
    Func.wp witV2CbEnv lk_sf_v2_ad_check.body
      (0x1000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) m0
      (fun (r, ()) m' => r = 0#64 ∧ cell (t := i32) 0x50000#64 15#32 m')
      (fun _ _ _ _ => False) ∧
    Func.wp witV2CbEnv lk_sf_v2_ad_ensure_sort.body
      (0x1000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) m0
      (fun (r, ()) m' => r = 0#64 ∧ cell (t := i32) 0x50000#64 15#32 m')
      (fun _ _ _ _ => False) ∧
    Func.wp witV2CbEnv lk_sf_v2_ad_is_def_eq.body
      (0x1000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) m0
      (fun (r, ()) m' => r = 0#32 ∧ cell (t := i32) 0x50000#64 15#32 m')
      (fun _ _ _ _ => False) := by
  let S_alloc : Spec [i64, i64, i64, i32] [i64] := fun _ m Q _ => Q (0#64, ()) m
  let S_bot1 : Spec [i64, i64, i64] [i64] := fun _ _ _ _ => False
  let S_bot2 : Spec [i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_bot0 : Spec [i64] [] := fun _ _ _ _ => False
  have hAlM : SpecMono S_alloc := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hB1M : SpecMono S_bot1 := fun _ _ _ _ _ _ h _ => False.elim h
  have hB2M : SpecMono S_bot2 := fun _ _ _ _ _ _ h _ => False.elim h
  have hB0M : SpecMono S_bot0 := fun _ _ _ _ _ _ h _ => False.elim h
  have hAl : witV2CbEnv.Has "lk_sf_v2_alloc_tc" S_alloc := fun _ _ _ _ h => by
    dsimp only [witV2CbEnv]; simp only [true_and, ↓reduceIte]; intro _; exact h
  have hMap : witV2CbEnv.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
    rintro ⟨te, ⟨⟩⟩ m Q _ h
    dsimp only [witV2CbEnv]
    simp only [show ("lk_sf_v2_tc_err_to_ad_err" = "lk_sf_v2_alloc_tc") = false by decide,
      ↓reduceIte, true_and]
    intro _ _; exact h
  have hC : witV2CbEnv.Has "lk_tc_check" S_bot1 := fun _ _ _ _ h => False.elim h
  have hE : witV2CbEnv.Has "lk_tc_ensure_sort" S_bot1 := fun _ _ _ _ h => False.elim h
  have hD : witV2CbEnv.Has "lk_tc_is_def_eq" S_bot2 := fun _ _ _ _ h => False.elim h
  have hF : witV2CbEnv.Has "lk_sf_v2_free_tc" S_bot0 := fun _ _ _ _ h => False.elim h
  have hm0 : (cell (t := i32) 0x50000#64 0#32 ⋆ emp)
      (([0, 0, 0, 0] : List UInt8).At 0x50000#64) := by
    rw [Std.ExtHashMap.sep_emp]
    exact (by rfl : ([0, 0, 0, 0] : List UInt8) = scalarToBytes i32 0#32) ▸ rfl
  have hStep : ∀ {m1 : Mem 64}, (cell (t := i32) 0x50000#64 15#32 ⋆ emp) m1 →
      cell (t := i32) 0x50000#64 15#32 m1 := fun h => by rwa [Std.ExtHashMap.sep_emp] at h
  refine ⟨lk_sf_v2_ad_check_wp_so witV2CbEnv hAlM hB1M hB0M hAl hC hMap hF _ _ _ _ ?_,
    lk_sf_v2_ad_ensure_sort_wp_so witV2CbEnv hAlM hB1M hB0M hAl hE hMap hF _ _ _ _ ?_,
    lk_sf_v2_ad_is_def_eq_wp_so witV2CbEnv hAlM hB2M hB0M hAl hD hMap hF _ _ _ _ ?_⟩
  · dsimp only [lkSfAdExprCbSpec, S_alloc, TypeChecker.EngineWpState.lkCps, sfWriteOptU32]
    rw [ite_eq_left rfl, ite_eq_right (by decide : (0x50000#64 : BitVec 64) ≠ 0#64)]
    exact ⟨0#32, emp, hm0, fun m1 h1 => ⟨rfl, hStep h1⟩⟩
  · dsimp only [lkSfAdExprCbSpec, S_alloc, TypeChecker.EngineWpState.lkCps, sfWriteOptU32]
    rw [ite_eq_left rfl, ite_eq_right (by decide : (0x50000#64 : BitVec 64) ≠ 0#64)]
    exact ⟨0#32, emp, hm0, fun m1 h1 => ⟨rfl, hStep h1⟩⟩
  · dsimp only [lkSfAdIsDefEqSpec, S_alloc, TypeChecker.EngineWpState.lkCps, sfWriteOptU32]
    rw [ite_eq_left rfl, ite_eq_right (by decide : (0x50000#64 : BitVec 64) ≠ 0#64)]
    exact ⟨0#32, emp, hm0, fun m1 h1 => ⟨rfl, hStep h1⟩⟩

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false`) & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_v3_safe_opaque_soundness_zero_hyp,
             ``wit_v3_safe_opaque_v2_callbacks_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 witStrAppendLkName
#assert_std3 witStrAppendVName
#assert_std3 witIdPropOv
#assert_std3 witStringOv
#assert_std3 witStrAppendOv
#assert_std3 witIdPropVTy
#assert_std3 witIdPropVVal
#assert_std3 witStringVTy
#assert_std3 witStringVVal
#assert_std3 witStrAppendVTy
#assert_std3 witStrAppendVVal
#assert_std3 witBaseEnv
#assert_std3 witBaseBud
#assert_std3 witBaseOc
#assert_std3 witEnv1
#assert_std3 witBud1
#assert_std3 witEnv2
#assert_std3 witBud2
#assert_std3 witEnv3
#assert_std3 witBud3
#assert_std3 witLkEnv3
#assert_std3 wit_v3_safe_opaque_soundness_zero_hyp
#assert_std3 witV2CbEnv
#assert_std3 wit_v3_safe_opaque_v2_callbacks_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWitness
