/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Driver Bridge — Shard 0: Inductive-Only Domain & Concrete `[Nat, idProp, idPropThm]`
  Constructive Witness (`SingleFile/UnivV2IndObsDriverWit`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Decidable Inductive-Only Domain (`v2IndObsIndOnlyDecl`,
   `lkSfV2SingleFileStd3NoMDataIndOnlyDom`, `lkSfV2SingleFileStd3NoMDataIndOnlyDom_props`):**
   accepts `100%` of malformed streams, empty `LKSF` `[]`, ALL `.inductDecl` streams (e.g.
   `[Nat]`, `[False, True, Bool]`), plus safely rejected `.opaqueDecl` / `.mutualDefnDecl`.
2. **Concrete Inductive-Bearing `.lksf` Streams & Constructive `SfBytesSoundDeclContainsCastB8`:**
   encodes `[Nat]` (`v2IndObsNatLksfBytes`) and `[Nat, idProp, idPropThm]`
   (`v2IndObsNatBothLksfBytes`), proving exact decoding, domain membership, `LkDeclStd3GateOk`
   on `Nat`, and constructive `SfBytesSoundDeclContainsCastB8 v2IndObsNatBothLksfBytes`!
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
    throwError "SingleFile.UnivV2IndObsDriverWit leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverWit

open LeanQbe.T LeanQbe.T.Native
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge
open Spec Spec.Cert Spec.Model Spec.ModelCastBase Spec.Consistency
open Wp ConcreteWitnesses
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec (sfDecodeFilePure)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData)
open Runtime.Spec (LkHeapMap)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2IndObsFieldBridgeBase (v2ObsNatLkIt)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_addDeclCastB_defn8)
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  SfBytesSoundDeclContainsCastB8 lkDeclDeclaredNames lkEnvContainsDecl_thm_of_addConst
  lkEnvContainsDecl_to_vEnv vEnvContainsDecl_induct_of_addInduct vEnvContainsDecl_to_lkEnv)

public section

/-- Pure check that a decoded `LkDecl` is either an inductive declaration (`.inductDecl`) or a
std3-rejected `.opaqueDecl` / `.mutualDefnDecl`. -/
@[expose] def v2IndObsIndOnlyDecl : LkDecl → Bool
  | .inductDecl _ _ _ _ | .opaqueDecl _ | .mutualDefnDecl _ => true
  | _ => false

/-- Decidable 1-input `.mdata`-free domain accepting 100% of malformed streams, empty `LKSF` `[]`,
ALL `.inductDecl`-only streams (e.g. `[Nat]`, `[False, True, Bool]`), plus safely rejected
`.opaqueDecl` / `.mutualDefnDecl`. -/
@[expose] def lkSfV2SingleFileStd3NoMDataIndOnlyDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => ds.all v2IndObsIndOnlyDecl

theorem lkSfV2SingleFileStd3NoMDataIndOnlyDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataIndOnlyDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds →
      ∀ d ∈ ds, v2IndObsIndOnlyDecl d = true := by
  unfold lkSfV2SingleFileStd3NoMDataIndOnlyDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec d hd => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; dsimp only at h2
  exact List.all_eq_true.mp h2 d hd

/-- Wire-decoded `Nat : Type` (`zero : Nat`, `succ : Nat → Nat`) `LkInductiveType` (wire flags
default to `false`; identical name, type, and constructors to `v2ObsNatLkIt`). -/
@[expose] def v2IndObsNatIt : LkInductiveType :=
  { v2ObsNatLkIt with hasLargeElim := false }

/-- Concrete `Nat : Type` (`zero : Nat`, `succ : Nat → Nat`) `LkDecl` decoded from LKSF v2. -/
@[expose] def v2IndObsNatDecl : LkDecl :=
  .inductDecl [] 0 [v2IndObsNatIt] false

/-- Concrete pure `.defnDecl`: `def idProp : Prop → Prop := fun P => P`. -/
@[expose] def v2IndObsIdPropVal : LkDefinitionVal :=
  ⟨⟨lkStrName1 "idProp", [], .forallE (lkStrName1 "P") (.sort .zero) (.sort .zero) .default⟩,
   .lam (lkStrName1 "P") (.sort .zero) (.bvar 0) .default, .opaqueHint, .safeDef, []⟩

/-- Concrete `LkDecl` wrapper for `v2IndObsIdPropVal`. -/
@[expose] def v2IndObsIdPropDecl : LkDecl := .defnDecl v2IndObsIdPropVal

/-- Concrete pure `.thmDecl`: `theorem idPropThm : ∀ P : Prop, P → P := fun _ h => h`. -/
@[expose] def v2IndObsIdPropThmVal : LkTheoremVal :=
  ⟨⟨lkStrName1 "idPropThm", [],
    .forallE (lkStrName1 "P") (.sort .zero)
      (.forallE (lkStrName1 "h") (.bvar 0) (.bvar 1) .default) .default⟩,
   .lam (lkStrName1 "P") (.sort .zero)
     (.lam (lkStrName1 "h") (.bvar 0) (.bvar 0) .default) .default,
   []⟩

/-- Concrete `LkDecl` wrapper for `v2IndObsIdPropThmVal`. -/
@[expose] def v2IndObsIdPropThmDecl : LkDecl := .thmDecl v2IndObsIdPropThmVal

/-- LKSF v2 byte stream encoding `[v2IndObsNatDecl]` (`Nat : Type`). -/
@[expose] def v2IndObsNatLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "n"]
    [.zero, .succ 0]
    [.sort 1, .const 1 [], .forallE 4 1 1 0]
    [.inductDecl [] 0 0 [(1, 0, [(2, 1), (3, 2)])]]

/-- Multi-decl inductive-bearing LKSF v2 byte stream encoding `[Nat, idProp, idPropThm]`. -/
@[expose] def v2IndObsNatBothLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "n",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .succ 0]
    [.sort 0, .sort 1, .const 1 [], .forallE 4 2 2 0,
     .bvar 0, .bvar 1, .forallE 7 0 0 0, .lam 7 0 4 0,
     .forallE 8 4 5 0, .forallE 7 0 8 0, .lam 8 4 4 0, .lam 7 0 10 0]
    [.inductDecl [] 0 0 [(1, 1, [(2, 2), (3, 3)])],
     .defnDecl 5 [] 6 7 0 0 1,
     .thmDecl 6 [] 9 11]

theorem v2IndObs_nat_decode :
    sfDecodeFilePure v2IndObsNatLksfBytes = some [v2IndObsNatDecl] := by
  t_kernel_rfl

theorem v2IndObs_nat_dom :
    lkSfV2SingleFileStd3NoMDataIndOnlyDom (1024 * 1024) maxNativeArenaBytes
      #[v2IndObsNatLksfBytes] = true := by
  unfold lkSfV2SingleFileStd3NoMDataIndOnlyDom
  rw [show (#[v2IndObsNatLksfBytes] : NativeInputs)[0]? = some v2IndObsNatLksfBytes from rfl]
  dsimp only; rw [v2IndObs_nat_decode]; t_kernel_rfl

theorem v2IndObs_natBoth_decode :
    sfDecodeFilePure v2IndObsNatBothLksfBytes =
      some [v2IndObsNatDecl, v2IndObsIdPropDecl, v2IndObsIdPropThmDecl] := by
  t_kernel_rfl

theorem v2IndObs_natBoth_noMData_dom :
    lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes
      #[v2IndObsNatBothLksfBytes] = true := by
  t_kernel_rfl

end

private theorem wit_ne_str1 (a b : String) (h : a.toUTF8.data.toList ≠ b.toUTF8.data.toList) :
    LkName.str .anonymous a.toUTF8.toList ≠ LkName.str .anonymous b.toUTF8.toList := by
  intro heq; injection heq with _ h2
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h2
  exact h h2

private theorem wit_ne_str1_str2 (a b c : String) :
    LkName.str .anonymous a.toUTF8.toList ≠
      LkName.str (LkName.str .anonymous b.toUTF8.toList) c.toUTF8.toList := by
  intro heq; injection heq with h1 _; cases h1

private theorem wit_ne_str2_str1 (a b c : String) :
    LkName.str (LkName.str .anonymous a.toUTF8.toList) b.toUTF8.toList ≠
      LkName.str .anonymous c.toUTF8.toList := by
  intro heq; injection heq with h1 _; cases h1

private theorem wit_ne_str2_fst (a b c d : String)
    (h : a.toUTF8.data.toList ≠ c.toUTF8.data.toList) :
    LkName.str (LkName.str .anonymous a.toUTF8.toList) b.toUTF8.toList ≠
      LkName.str (LkName.str .anonymous c.toUTF8.toList) d.toUTF8.toList := by
  intro heq; injection heq with h1 _
  exact wit_ne_str1 a c h h1

private theorem wit_ne_str2_snd (a b c : String)
    (h : b.toUTF8.data.toList ≠ c.toUTF8.data.toList) :
    LkName.str (LkName.str .anonymous a.toUTF8.toList) b.toUTF8.toList ≠
      LkName.str (LkName.str .anonymous a.toUTF8.toList) c.toUTF8.toList := by
  intro heq; injection heq with _ h2
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h2
  exact h h2

public section

/-- `LkDeclStd3GateOk` acceptance proof for `Nat : Type` (`v2IndObsNatDecl`) from the empty env. -/
theorem v2IndObs_nat_gate_ok :
    LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty v2IndObsNatDecl := by
  refine ⟨rfl, fun it hit => ?_⟩
  rcases List.mem_singleton.mp hit with rfl
  refine ⟨⟨wit_ne_str1 "Nat" "Quot" (by decide), wit_ne_str1_str2 "Nat" "Quot" "mk",
      wit_ne_str1_str2 "Nat" "Quot" "lift", wit_ne_str1_str2 "Nat" "Quot" "ind"⟩,
    fun c hc => ?_⟩
  simp only [v2IndObsNatIt, v2ObsNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨wit_ne_str2_str1 "Nat" "zero" "Quot", wit_ne_str2_fst "Nat" "zero" "Quot" "mk"
      (by decide), wit_ne_str2_fst "Nat" "zero" "Quot" "lift" (by decide),
      wit_ne_str2_fst "Nat" "zero" "Quot" "ind" (by decide)⟩
  · exact ⟨wit_ne_str2_str1 "Nat" "succ" "Quot", wit_ne_str2_fst "Nat" "succ" "Quot" "mk"
      (by decide), wit_ne_str2_fst "Nat" "succ" "Quot" "lift" (by decide),
      wit_ne_str2_fst "Nat" "succ" "Quot" "ind" (by decide)⟩

end

private theorem wit_vName_nat_eq : lkNameToVName v2ObsNatLkIt.name = vNameNat := rfl

private theorem wit_vName_natZero_eq :
    lkNameToVName (.str v2ObsNatLkIt.name "zero".toUTF8.toList) = vNameNatZero := rfl

private theorem wit_vName_natSucc_eq :
    lkNameToVName (.str v2ObsNatLkIt.name "succ".toUTF8.toList) = vNameNatSucc := rfl

private theorem wit_nat_wf_empty : vNatDecl.WF Spec.VEnv.empty := by
  let natZeroCtor : VInductCtor :=
    { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
  let natSuccCtor : VInductCtor :=
    { name := vNameNatSucc, fields := [.const vNameNat []],
      fieldSorts := [.succ .zero], indices := [] }
  have hRecTrue : vNatDecl.isRec = true := by
    simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vNatDecl]
  have hRf0 : vNatDecl.recFieldsOf natZeroCtor = [] := rfl
  have hRf1 : vNatDecl.recFieldsOf natSuccCtor = [(0, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl, natSuccCtor]
  have hNatSynth : vNatDecl.synthClosedBool = true := by
    have hNonRec : vNatDecl.isNonRecStruct = false := by
      simp [VInductDecl.isNonRecStruct, hRecTrue]
    have hUnit : vNatDecl.isUnitStruct = false := by
      simp [VInductDecl.isUnitStruct, hRecTrue]
    have hMinor : vNatDecl.minorTele =
        [vNatDecl.minorBase 0 natZeroCtor, (vNatDecl.minorBase 0 natSuccCtor).liftN 1 0] := rfl
    have hMinorBase0 : vNatDecl.minorBase 0 natZeroCtor =
        .app (.bvar 0) (.const vNameNatZero []) := rfl
    have hMinorBase1 : vNatDecl.minorBase 0 natSuccCtor =
        .forallE (.const vNameNat [])
          (.forallE (.app (.bvar 1) (.bvar 0))
            (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      unfold VInductDecl.minorBase; rw [hRf1]; rfl
    have hIota : vNatDecl.iotaDefEqs =
        [vNatDecl.mkIotaDefEq 0 0
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natZeroCtor,
         vNatDecl.mkIotaDefEq 0 1
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natSuccCtor] :=
      rfl
    unfold VInductDecl.synthClosedBool
    rw [VInductDecl.allDefEqs, hIota]
    simp only [VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, hNonRec, hUnit, VInductDecl.recTypeExpr, VInductDecl.mkIotaDefEq,
      hMinor, hMinorBase0, hMinorBase1, hRf0, hRf1]
    decide
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool hNatSynth }
  · simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    · have hNatTy : (vNatDecl.addIndTypes Spec.VEnv.empty).HasType 0 []
          (.const vNameNat []) (.sort (.succ .zero)) := by
        simpa [VEnv.HasType, VExpr.instL, VLevel.inst] using
          Spec.VEnv.IsDefEq.constDF (env := vNatDecl.addIndTypes Spec.VEnv.empty) (U := 0) (Γ := [])
            (ls1 := []) (ls2 := [])
            (by simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
              VInductDecl.indTypeExpr, VExpr.foralls] :
              (vNatDecl.addIndTypes Spec.VEnv.empty).constants vNameNat =
                some ⟨0, .sort (.succ .zero)⟩)
            rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      have hpos : vNatDecl.IsPosField 0 (.const vNameNat []) := by
        right
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
          VInductDecl.indLvls, VLevel.params, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.numParams, VExpr.bvars, vNatDecl]
      exact ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) hNatTy hpos .nil,
        (fun _ h => nomatch h), .nil⟩

private theorem wit_nat_respectsStdHooks : RespectsStdHooks (.induct vNatDecl) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hm; simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vNatDecl,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm;
     rcases hm with h | h | h | h)
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Eq")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Iff")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nonempty")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Quot")
  · exact absurd h.symm (VName.mkStr1_ne_mkStr2 "Nat" "Quot" "mk")
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "False")

private theorem wit_nat_inductWFB8 :
    InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty vNatDecl (fun _ => True) := by
  refine ⟨wit_nat_wf_empty, fun us _ _ =>
    ⟨by dsimp [vNatDecl, VLevel.eval]; decide, .nil, ?_, ?_⟩⟩
  · intro it hit; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, .nil⟩
    · have hNatTyB : HasTypeB (fun k => k ≤ 8)
          (addIndTypesBudget VBudget.empty vNatDecl (fun _ => True))
          (vNatDecl.addIndTypes Spec.VEnv.empty) 0 (fun i => us.getD i 0) []
          (.const vNameNat []) (.sort (.succ .zero)) := by
        simpa [HasTypeB, VExpr.instL, VLevel.inst] using
          IsDefEqB.constDF (InBound := fun k => k ≤ 8)
            (bud := addIndTypesBudget VBudget.empty vNatDecl (fun _ => True))
            (env := vNatDecl.addIndTypes Spec.VEnv.empty) (U := 0) (v := fun i => us.getD i 0)
            (Γ := []) (ls1 := []) (ls2 := [])
            (by simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
              VInductDecl.indTypeExpr, VExpr.foralls] :
              (vNatDecl.addIndTypes Spec.VEnv.empty).constants vNameNat =
                some ⟨0, .sort (.succ .zero)⟩)
            rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
            (by simp [addIndTypesBudget, VInductDecl.indNames, vNatDecl])
      have hpos : vNatDecl.IsPosField 0 (.const vNameNat []) := by
        right
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
          VInductDecl.indLvls, VLevel.params, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.numParams, VExpr.bvars, vNatDecl]
      exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by dsimp [VLevel.eval]; decide)
        hNatTyB hpos .nil, .nil⟩

private theorem wit_nat_trEnv :
    let budN := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vNatDecl (fun _ => True)
    let envN := vNatDecl.addInduct Spec.VEnv.empty
    let ocN := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx
    let natNm := v2ObsNatLkIt.name
    let zeroNm := LkName.str natNm "zero".toUTF8.toList
    let succNm := LkName.str natNm "succ".toUTF8.toList
    let recNm := LkName.str natNm "rec".toUTF8.toList
    let natC : LkExpr := .const natNm []
    let succTy : LkExpr := .forallE (lkStrName1 "n") natC natC .default
    let iv : LkInductiveVal :=
      ⟨⟨natNm, [], .sort (.succ .zero)⟩, 0, 0, [natNm], [zeroNm, succNm], 0, true, false, false,
        false, false, false, true, false⟩
    let cvZ : LkConstructorVal := ⟨⟨zeroNm, [], natC⟩, natNm, 0, 0, 0, false⟩
    let cvS : LkConstructorVal := ⟨⟨succNm, [], succTy⟩, natNm, 1, 0, 1, false⟩
    let mNm := lkStrName1 "motive"; let zNm := lkStrName1 "zero"; let sNm := lkStrName1 "succ"
    let tNm := lkStrName1 "t"; let nNm := lkStrName1 "n"; let uNm := lkStrName1 "u"
    let recTy : LkExpr :=
      .forallE mNm (.forallE tNm natC (.sort (.param uNm)) .default)
        (.forallE zNm (.app (.bvar 0) (.const zeroNm []))
          (.forallE sNm (.forallE nNm natC
              (.forallE (lkStrName1 "ih") (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const succNm []) (.bvar 1))) .default) .default)
            (.forallE tNm natC (.app (.bvar 3) (.bvar 0)) .default) .default) .default) .default
    let rv : LkRecursorVal := ⟨⟨recNm, [uNm], recTy⟩, [natNm], 0, 0, 1, 2, [], false, false⟩
    let lkeN : LkEnv :=
      { constants := [(recNm, .recInfo rv), (succNm, .ctorInfo cvS), (zeroNm, .ctorInfo cvZ),
          (natNm, .inductInfo iv)], quotInit := false, trustLevel := 0 }
    WFStd3CastB (fun k => k ≤ 8) budN budN envN ocN ∧
    TrEnvCastB (fun k => k ≤ 8) budN budN envN ocN lkeN ∧
    EnvFreshAligned lkeN envN ∧
    Spec.VEnv.empty.LE envN ∧
    LkEnvContainsDecl lkeN v2IndObsNatDecl ∧
    VEnvContainsDecl envN v2IndObsNatDecl := by
  intro budN envN ocN natNm zeroNm succNm recNm natC succTy iv cvZ cvS mNm zNm sNm tNm nNm
    uNm recTy rv lkeN
  have hStep : AddDeclCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.induct vNatDecl) budN budN envN :=
    .induct wit_nat_inductWFB8 wit_nat_respectsStdHooks
  have hwfN : WFStd3CastB (fun k => k ≤ 8) budN budN envN ocN :=
    .decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hStep
  have hVNeRN : vNameNat.mkRec ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat"
  have hVNeRZ : vNameNat.mkRec ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
  have hVNeRS : vNameNat.mkRec ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hVNeSN : vNameNatSucc ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nat"
  have hVNeSZ : vNameNatSucc ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
  have hVNeZN : vNameNatZero ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nat"
  have hRecV : lkNameToVName recNm = vNameNat.mkRec := rfl
  have hConstN : envN.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [envN, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls, hVNeRN.symm, hVNeSN.symm,
      hVNeZN.symm]
  have hConstZ : envN.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    simp only [envN, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, List.foldl, hVNeRZ.symm, hVNeSZ.symm, ↓reduceIte]
    rfl
  have hConstS : envN.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    simp only [envN, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, List.foldl, hVNeRS.symm, ↓reduceIte]
    rfl
  have hConstR : envN.constants vNameNat.mkRec =
      some ⟨1, .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat [])
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))⟩ := by
    simp only [envN, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, List.foldl, ↓reduceIte]
    have hRf1 : vNatDecl.recFieldsOf
        { name := vNameNatSucc, fields := [.const vNameNat []],
          fieldSorts := [.succ .zero], indices := [] } = [(0, [], 0, [])] := by
      simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
        VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
        VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
        VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]
    have hMinorBase1 : vNatDecl.minorBase 0
        { name := vNameNatSucc, fields := [.const vNameNat []],
          fieldSorts := [.succ .zero], indices := [] } =
        .forallE (.const vNameNat [])
          (.forallE (.app (.bvar 1) (.bvar 0))
            (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      unfold VInductDecl.minorBase; rw [hRf1]; rfl
    have hRecEq : vNatDecl.recTypeExpr 0
        { name := vNameNat, indices := [],
          ctors := [{ name := vNameNatZero, fields := [], fieldSorts := [], indices := [] },
            { name := vNameNatSucc, fields := [.const vNameNat []],
              fieldSorts := [.succ .zero], indices := [] }] } =
        .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
          (.forallE (.app (.bvar 0) (.const vNameNatZero []))
            (.forallE (.forallE (.const vNameNat [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
              (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
      have hM : vNatDecl.minorTele =
          [.app (.bvar 0) (.const vNameNatZero []),
           (vNatDecl.minorBase 0
             { name := vNameNatSucc, fields := [.const vNameNat []],
               fieldSorts := [.succ .zero], indices := [] }).liftN 1 0] := rfl
      unfold VInductDecl.recTypeExpr; rw [hM, hMinorBase1]; rfl
    dsimp only [vNatDecl] at hRecEq; rw [hRecEq]; rfl
  have hTrN : TrEnvCastB (fun k => k ≤ 8) budN budN envN ocN lkeN := by
    refine ⟨hwfN, ?_, (fun h => by cases h), ?_⟩
    · intro nm ci hfind
      simp only [lkeN, LkEnv.find?, List.find?_cons] at hfind
      split at hfind
      · rename_i hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        refine ⟨_, hRecV ▸ hConstR, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_⟩
        refine .forallE (.forallE (.const rfl) (.sort (by
            simp [lkLevelToVLevel, lkLookupParamIdx, LkConstInfo.toConstantVal, rv])))
          (.forallE (.app (.bvar rfl) (.const rfl))
            (.forallE (.forallE (.const rfl)
                (.forallE (.app (.bvar rfl) (.bvar rfl))
                  (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
              (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))
      split at hfind
      · rename_i _ hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        exact ⟨_, wit_vName_natSucc_eq ▸ hConstS, List.nodup_nil, rfl,
          .forallE (.const rfl) (.const rfl)⟩
      split at hfind
      · rename_i _ _ hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        exact ⟨_, wit_vName_natZero_eq ▸ hConstZ, List.nodup_nil, rfl, .const rfl⟩
      split at hfind
      · rename_i _ _ _ hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        exact ⟨_, wit_vName_nat_eq ▸ hConstN, List.nodup_nil, rfl, .sort rfl⟩
      · simp at hfind
    · intro nm dv hfind
      dsimp only [LkEnv.findDefn?] at hfind
      split at hfind
      · rename_i dv' hEq
        simp only [lkeN, LkEnv.find?, List.find?_cons] at hEq
        split at hEq; · cases hEq
        split at hEq; · cases hEq
        split at hEq; · cases hEq
        split at hEq; · cases hEq
        simp at hEq
      · cases hfind
  have hAlN : EnvFreshAligned lkeN envN := by
    intro nm hnone
    simp only [lkeN, LkEnv.find?, List.find?_cons] at hnone
    have h1 : nm ≠ recNm := fun h => by
      have hb : (recNm == nm) = true := beq_iff_eq.mpr h.symm
      rw [hb] at hnone; cases hnone
    rw [beq_eq_false_iff_ne.mpr (Ne.symm h1)] at hnone
    have h2 : nm ≠ succNm := fun h => by
      have hb : (succNm == nm) = true := beq_iff_eq.mpr h.symm
      rw [hb] at hnone; cases hnone
    rw [beq_eq_false_iff_ne.mpr (Ne.symm h2)] at hnone
    have h3 : nm ≠ zeroNm := fun h => by
      have hb : (zeroNm == nm) = true := beq_iff_eq.mpr h.symm
      rw [hb] at hnone; cases hnone
    rw [beq_eq_false_iff_ne.mpr (Ne.symm h3)] at hnone
    have h4 : nm ≠ natNm := fun h => by
      have hb : (natNm == nm) = true := beq_iff_eq.mpr h.symm
      rw [hb] at hnone; cases hnone
    have hInj : ∀ a b, lkNameToVName a = lkNameToVName b → a = b := fun a b hab => by
      have := congrArg vNameToLkName hab
      rwa [vNameToLkName_lkNameToVName, vNameToLkName_lkNameToVName] at this
    have hv1 : lkNameToVName nm ≠ vNameNat.mkRec := fun h => h1 (hInj _ _ (h.trans hRecV.symm))
    have hv2 : lkNameToVName nm ≠ vNameNatSucc := fun h =>
      h2 (hInj _ _ (h.trans wit_vName_natSucc_eq.symm))
    have hv3 : lkNameToVName nm ≠ vNameNatZero := fun h =>
      h3 (hInj _ _ (h.trans wit_vName_natZero_eq.symm))
    have hv4 : lkNameToVName nm ≠ vNameNat := fun h =>
      h4 (hInj _ _ (h.trans wit_vName_nat_eq.symm))
    simp [envN, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, hv1, hv2, hv3, hv4, Spec.VEnv.empty]
  have hVc : VEnvContainsDecl envN v2IndObsNatDecl := by
    change VEnvContainsDecl (vNatDecl.addInduct Spec.VEnv.empty) (.inductDecl [] 0 [v2IndObsNatIt]
      false)
    refine vEnvContainsDecl_induct_of_addInduct fun it hit => ?_
    rcases List.mem_singleton.mp hit with rfl
    refine ⟨⟨vNameNat, [], [⟨vNameNatZero, [], [], []⟩,
        ⟨vNameNatSucc, [.const vNameNat []], [.succ .zero], []⟩]⟩,
      List.mem_singleton_self _, wit_vName_nat_eq.symm, fun c hc => ?_⟩
    simp only [v2IndObsNatIt, v2ObsNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, List.mem_cons_self, wit_vName_natZero_eq.symm⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, wit_vName_natSucc_eq.symm⟩
  exact ⟨hwfN, hTrN, hAlN, hStep.le, vEnvContainsDecl_to_lkEnv hAlN hVc, hVc⟩

public section

/-- Constructive `0`-hyp **`SfBytesSoundDeclContainsCastB8 v2IndObsNatLksfBytes`** witness on
`Nat : Type` (`Nat`, `Nat.zero`, `Nat.succ`). -/
theorem v2IndObs_nat_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2IndObsNatLksfBytes := by
  refine ⟨[v2IndObsNatDecl], v2IndObs_nat_decode, ?_⟩
  obtain ⟨hwfN, hTrN, hAlN, hLeN, hCLN, hCVN⟩ := wit_nat_trEnv
  exact ⟨_, _, _, _, _, hwfN, hTrN, hAlN, hLeN,
    fun hF => wfStd3CastB_consistent_bounded hwfN hF, fun d hd => by
      rcases List.mem_singleton.mp hd with rfl; exact ⟨hCLN, hCVN⟩⟩

/-- Constructive `0`-hyp **`SfBytesSoundDeclContainsCastB8 v2IndObsNatBothLksfBytes`** witness
proving REAL `WFStd3CastB` + `TrEnvCastB` + `EnvFreshAligned` + `¬ ∃ t, HasTypeCastB ... False`
+ `LkEnvContainsDecl ∧ VEnvContainsDecl` on ALL THREE declarations `[Nat, idProp, idPropThm]`! -/
theorem v2IndObs_natBoth_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2IndObsNatBothLksfBytes := by
  refine ⟨[v2IndObsNatDecl, v2IndObsIdPropDecl, v2IndObsIdPropThmDecl], v2IndObs_natBoth_decode, ?_⟩
  obtain ⟨hwfN, hTrN, hAlN, hLeN, _, hCVN⟩ := wit_nat_trEnv
  let budN := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vNatDecl (fun _ => True)
  let envN := vNatDecl.addInduct Spec.VEnv.empty
  let ocN := fun I np ni nf nrecs curIdx =>
    False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx
  let natNm := v2ObsNatLkIt.name
  let zeroNm := LkName.str natNm "zero".toUTF8.toList
  let succNm := LkName.str natNm "succ".toUTF8.toList
  let recNm := LkName.str natNm "rec".toUTF8.toList
  let natC : LkExpr := .const natNm []
  let succTy : LkExpr := .forallE (lkStrName1 "n") natC natC .default
  let iv : LkInductiveVal :=
    ⟨⟨natNm, [], .sort (.succ .zero)⟩, 0, 0, [natNm], [zeroNm, succNm], 0, true, false, false,
      false, false, false, true, false⟩
  let cvZ : LkConstructorVal := ⟨⟨zeroNm, [], natC⟩, natNm, 0, 0, 0, false⟩
  let cvS : LkConstructorVal := ⟨⟨succNm, [], succTy⟩, natNm, 1, 0, 1, false⟩
  let mNm := lkStrName1 "motive"; let zNm := lkStrName1 "zero"; let sNm := lkStrName1 "succ"
  let tNm := lkStrName1 "t"; let nNm := lkStrName1 "n"; let uNm := lkStrName1 "u"
  let recTy : LkExpr :=
    .forallE mNm (.forallE tNm natC (.sort (.param uNm)) .default)
      (.forallE zNm (.app (.bvar 0) (.const zeroNm []))
        (.forallE sNm (.forallE nNm natC
            (.forallE (lkStrName1 "ih") (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const succNm []) (.bvar 1))) .default) .default)
          (.forallE tNm natC (.app (.bvar 3) (.bvar 0)) .default) .default) .default) .default
  let rv : LkRecursorVal := ⟨⟨recNm, [uNm], recTy⟩, [natNm], 0, 0, 1, 2, [], false, false⟩
  let lkeN : LkEnv :=
    { constants := [(recNm, .recInfo rv), (succNm, .ctorInfo cvS), (zeroNm, .ctorInfo cvZ),
        (natNm, .inductInfo iv)], quotInit := false, trustLevel := 0 }
  have hFresh1Lk : lkeN.find? v2IndObsIdPropVal.toConstantVal.name = none := by
    simp only [lkeN, LkEnv.find?, List.find?_cons, Option.map, recNm, succNm, zeroNm, natNm,
      v2ObsNatLkIt, v2IndObsIdPropVal, lkStrName1]
    rw [beq_eq_false_iff_ne.mpr (wit_ne_str2_str1 "Nat" "rec" "idProp"),
      beq_eq_false_iff_ne.mpr (wit_ne_str2_str1 "Nat" "succ" "idProp"),
      beq_eq_false_iff_ne.mpr (wit_ne_str2_str1 "Nat" "zero" "idProp"),
      beq_eq_false_iff_ne.mpr (wit_ne_str1 "Nat" "idProp" (by decide))]; rfl
  have hFresh1V := hAlN _ hFresh1Lk
  have hRefN : LkEnvDataReflectsLkEnv LkHeapMap.empty LkDecodeEnvData.empty lkeN :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hGate1 : LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty v2IndObsIdPropDecl :=
    ⟨rfl, ⟨wit_ne_str1 "idProp" "Quot" (by decide), wit_ne_str1_str2 "idProp" "Quot" "mk",
      wit_ne_str1_str2 "idProp" "Quot" "lift", wit_ne_str1_str2 "idProp" "Quot" "ind"⟩,
     ⟨wit_ne_str1 "idProp" "Eq" (by decide), wit_ne_str1 "idProp" "Iff" (by decide),
      wit_ne_str1 "idProp" "Nonempty" (by decide), wit_ne_str1 "idProp" "False" (by decide)⟩⟩
  have hPol1 : Std3DeclPolicy envN lkeN v2IndObsIdPropDecl :=
    UnivV2CapstoneSoundStepGates.lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook
      hGate1 hRefN (fun _ _ h => by cases h)
  let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
  let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
  let nm1 := lkNameToVName v2IndObsIdPropVal.toConstantVal.name
  let env1 := (envN.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
    ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
  have hStep1 := ad_addDeclCastB_defn8 (budSub := budN) (bud := budN) (env := envN) (oc := ocN)
    (nm := nm1) (uv := 0) (ty' := ty1') (val' := val1') (okVal := fun _ => True)
    hwfN.sub_le hFresh1V (hPol1.2 ty1' val1') ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩ rfl rfl (fun _ _ _ =>
      .lamDF (u := .succ .zero) (by simp [VLevel.eval])
        (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])) (.bvar .zero))
  have hwf1 := WFStd3CastB.decl hwfN hStep1; have hle1 := hStep1.le
  let lke1 : LkEnv :=
    { lkeN with constants := (v2IndObsIdPropVal.toConstantVal.name, .defnInfo v2IndObsIdPropVal) ::
        lkeN.constants }
  have hAdd1 : lkeN.addConst (.defnInfo v2IndObsIdPropVal) = some lke1 := by
    simp [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal, hFresh1Lk,
      lke1]
  have hTr1 := trEnvCastB_addConst_cic hTrN hwf1 hle1 hAdd1 List.nodup_nil
    (.forallE (.sort rfl) (.sort rfl))
    (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal, v2IndObsIdPropVal, nm1, ty1'])
    (fun dv0 hci _ => by
      injection hci with hEq; subst hEq; exact ⟨val1', .lam (.sort rfl) (.bvar rfl), Or.inr rfl⟩)
  have hAl1 : EnvFreshAligned lke1 env1 := envFreshAligned_addDefn hAlN hAdd1
  have hNe12 : v2IndObsIdPropThmVal.toConstantVal.name ≠ v2IndObsIdPropVal.toConstantVal.name :=
    wit_ne_str1 "idPropThm" "idProp" (by decide)
  have hFresh2Lk : lke1.find? v2IndObsIdPropThmVal.toConstantVal.name = none := by
    simp only [lke1, lkeN, LkEnv.find?, List.find?_cons, Option.map]
    rw [beq_eq_false_iff_ne.mpr hNe12.symm]
    dsimp only [recNm, succNm, zeroNm, natNm, v2ObsNatLkIt, v2IndObsIdPropThmVal, lkStrName1]
    rw [beq_eq_false_iff_ne.mpr (wit_ne_str2_str1 "Nat" "rec" "idPropThm"),
      beq_eq_false_iff_ne.mpr (wit_ne_str2_str1 "Nat" "succ" "idPropThm"),
      beq_eq_false_iff_ne.mpr (wit_ne_str2_str1 "Nat" "zero" "idPropThm"),
      beq_eq_false_iff_ne.mpr (wit_ne_str1 "Nat" "idPropThm" (by decide))]; rfl
  have hFresh2V := hAl1 _ hFresh2Lk
  have hRef1 : LkEnvDataReflectsLkEnv LkHeapMap.empty LkDecodeEnvData.empty lke1 :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hGate2 : LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty v2IndObsIdPropThmDecl :=
    ⟨⟨wit_ne_str1 "idPropThm" "Quot" (by decide), wit_ne_str1_str2 "idPropThm" "Quot" "mk",
      wit_ne_str1_str2 "idPropThm" "Quot" "lift", wit_ne_str1_str2 "idPropThm" "Quot" "ind"⟩,
     ⟨wit_ne_str1 "idPropThm" "Eq" (by decide), wit_ne_str1 "idPropThm" "Iff" (by decide),
      wit_ne_str1 "idPropThm" "Nonempty" (by decide), wit_ne_str1 "idPropThm" "False" (by decide)⟩⟩
  have hPol2 : Std3DeclPolicy env1 lke1 v2IndObsIdPropThmDecl :=
    UnivV2CapstoneSoundStepGates.lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook
      hGate2 hRef1 (fun _ _ h => by cases h)
  let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
  let val2' : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
  let nm2 := lkNameToVName v2IndObsIdPropThmVal.toConstantVal.name
  let bS1 := budDefn8Sub budN nm1 0 ty1' val1' (fun _ => True)
  let b1 := budDefn8 budN nm1 0 ty1' val1' (fun _ => True)
  let oc1 := fun I np ni nf nrecs curIdx =>
    ocN I np ni nf nrecs curIdx ∨ DeclOneCtorField (.defn nm1 0 ty1' val1') I np ni nf nrecs curIdx
  have hSubLE1 := hwf1.sub_le
  have hStep2 : AddDeclCastB (fun k => k ≤ 8) bS1 b1 env1 oc1 (.thm nm2 0 ty2' val2')
      (budThm8 bS1 nm2 (fun _ => True)) (budThm8 b1 nm2 (fun _ => True))
      (env1.addConstRaw nm2 ⟨0, ty2'⟩) :=
    .thm hFresh2V (hPol2 ty2' val2')
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.one_lt_two⟩⟩⟩
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.zero_lt_two⟩⟩⟩ rfl rfl
      (by funext c us; dsimp only [budThm8, bS1, b1]; rw [hSubLE1.1]) hSubLE1.2
      (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ _ =>
        .lamDF (u := .succ .zero) (by simp [VLevel.eval])
          (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
          (.lamDF (u := .zero) (by simp [VLevel.eval]) (.bvar .zero) (.bvar .zero)))
  have hwf2 := WFStd3CastB.decl hwf1 hStep2; have hle2 := hStep2.le
  let lke2 : LkEnv :=
    { lke1 with constants := (v2IndObsIdPropThmVal.toConstantVal.name,
        .thmInfo v2IndObsIdPropThmVal) :: lke1.constants }
  have hAdd2 : lke1.addConst (.thmInfo v2IndObsIdPropThmVal) = some lke2 := by
    simp [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal, hFresh2Lk,
      lke2]
  have hTr2 := trEnvCastB_addConst_cic hTr1 hwf2 hle2 hAdd2 List.nodup_nil
    (.forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl)))
    (by simp [nm2, ty2', VExpr.liftN, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal, v2IndObsIdPropThmVal]) (fun _ hc => by cases hc)
  have hAl2 : EnvFreshAligned lke2 (env1.addConstRaw nm2 ⟨0, ty2'⟩) :=
    envFreshAligned_addConstRaw hAl1 hAdd2
  have hLe12 : envN.LE (env1.addConstRaw nm2 ⟨0, ty2'⟩) := Spec.VEnv.le_trans hle1 hle2
  have hCVNat2 : VEnvContainsDecl (env1.addConstRaw nm2 ⟨0, ty2'⟩) v2IndObsNatDecl :=
    fun nm hnm => let ⟨vc, hvc⟩ := hCVN nm hnm; ⟨vc, hLe12.1 _ _ hvc⟩
  have hCont1Lk : LkEnvContainsDecl lke2 v2IndObsIdPropDecl := by
    intro nm hnm; simp only [v2IndObsIdPropDecl, lkDeclDeclaredNames, List.mem_singleton] at hnm
    subst hnm
    exact ⟨.defnInfo v2IndObsIdPropVal, by simp [lke2, lke1, LkEnv.find?, beq_iff_eq, hNe12]⟩
  have hCont2Lk := lkEnvContainsDecl_thm_of_addConst hAdd2
  refine ⟨_, _, _, lke2, _, hwf2, hTr2, hAl2, Spec.VEnv.le_trans hLeN hLe12,
    fun hF => wfStd3CastB_consistent_bounded hwf2 hF, fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨vEnvContainsDecl_to_lkEnv hAl2 hCVNat2, hCVNat2⟩
  · exact ⟨hCont1Lk, lkEnvContainsDecl_to_vEnv hTr2 hCont1Lk⟩
  · exact ⟨hCont2Lk, lkEnvContainsDecl_to_vEnv hTr2 hCont2Lk⟩

end

#assert_std3 v2IndObsIndOnlyDecl
#assert_std3 lkSfV2SingleFileStd3NoMDataIndOnlyDom
#assert_std3 lkSfV2SingleFileStd3NoMDataIndOnlyDom_props
#assert_std3 v2IndObsNatIt
#assert_std3 v2IndObsNatDecl
#assert_std3 v2IndObsIdPropVal
#assert_std3 v2IndObsIdPropDecl
#assert_std3 v2IndObsIdPropThmVal
#assert_std3 v2IndObsIdPropThmDecl
#assert_std3 v2IndObsNatLksfBytes
#assert_std3 v2IndObsNatBothLksfBytes
#assert_std3 v2IndObs_nat_decode
#assert_std3 v2IndObs_nat_dom
#assert_std3 v2IndObs_natBoth_decode
#assert_std3 v2IndObs_natBoth_noMData_dom
#assert_std3 v2IndObs_nat_gate_ok
#assert_std3 v2IndObs_nat_sound_constructive
#assert_std3 v2IndObs_natBoth_sound_constructive

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverWit
