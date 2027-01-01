/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverWit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Multi-Inductive + Accepted `Eq.{u}` & `.quotDecl` Zero-Hyp — Shard 6a:
  Constructive Pure `SfBytesSoundDeclContainsCastB8` Witnesses
  (`SingleFile/UnivV2MultiIndQuotWit`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Constructively proves `SfBytesSoundDeclContainsCastB8` (19-rule `CastB` `WFStd3CastB`,
`TrEnvCastB`, `EnvFreshAligned`, `VEnv.empty.LE`, consistency, AND full declaration containment!)
plus compile-time `MetaM`-verified `0`-hyp (`raw & whnf isForall = false`, every whnf conjunct
non-trivial) arch-free witness **`v2Miq_archFree_sound_zero_hyp_witness`** certifying BOTH domain
membership AND `SfBytesSoundDeclContainsCastB8` on:
1. `[Eq.{u}, .quotDecl]` (`v2MiqEqQuotLksfBytes` — genuinely accepted `.quotDecl`!),
2. `[idProp, idPropThm, Eq.{u}, .quotDecl]` (`v2MiqMixedEqQuotLksfBytes`),
3. `[False, MyNat, MyList.{u}, Eq.{u}, .quotDecl]` (`v2MiqMulti4EqQuotLksfBytes`),
4. `[idProp, idPropThm, MyNat, MyList.{u}]` (`v2MiqMixedMulti2LksfBytes`),
5. `[False, Nat, String, ByteArray, Eq.{u}]` (`v2MiqKissatCore5LksfBytes`),
6. `[False, Nat, String, ByteArray, Eq.{u}, .quotDecl]` (`v2MiqKissatCore5QuotLksfBytes`),
plus domain membership on `[.quotDecl]` without `Eq` (`v2MiqQuotNoEqLksfBytes`, safely rejected)!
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
    throwError "SingleFile.UnivV2MultiIndQuotWit leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotWit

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv
  LkDeclStd3GateOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
  (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
  (ad_addDeclCastB_defn8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv (tcOkVal3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
  (v2Ind_recTypeExpr_instZero)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
  (v2Ind_extract_wfbSem_and_regimes)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase (lkMkRecName_eq_vNameMkRec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverWit
  (v2IndObsIdPropVal v2IndObsIdPropThmVal v2IndObsIdPropDecl v2IndObsIdPropThmDecl)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngTop (v2IndTcEngMyListLkIt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec

/-! ## 1. Pure Compositional Witness State & Step Lemmas -/

private def witOk (ds : List LkDecl) (hasNat hasEqRefl hasEq : Bool)
    (used : List LkName) : Prop :=
  ∃ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv),
    WFStd3CastB (fun k => k ≤ 8) budSub bud env oc ∧
    TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧ Spec.VEnv.empty.LE env ∧
    lkenv.quotInit = false ∧
    v2MiqNatInv hasNat budSub env lkenv ∧
    v2MiqNoEqReflInv hasEqRefl lkenv ∧
    (hasEq = true →
      lkQuotCheckEqTypePure lkenv = true ∧
      (∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]) ∧
      (∀ cv, lkenv.find? (lkStrName2 "Eq" "refl") = some cv → ∀ rv, cv ≠ .recInfo rv)) ∧
    (∀ nm, nm ∉ used → lkenv.find? nm = none) ∧
    (∀ d ∈ ds, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d)

private theorem witOk_empty : witOk [] false false false [] :=
  ⟨VBudget.empty, VBudget.empty, (fun _ _ _ _ _ _ => False), {}, Spec.VEnv.empty,
   WFStd3CastB.empty rfl (fun _ _ h => h), trEnvCastB_empty rfl (fun _ _ h => h),
   envFreshAligned_empty, Spec.VEnv.le_refl _, rfl,
   (fun h => by cases h), (fun _ => rfl), (fun h => by cases h),
   (fun _ _ => rfl), (fun _ h => nomatch h)⟩

private theorem witOk_to_sound {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {used : List LkName} (h : witOk ds hasNat hasEqRefl hasEq used) :
    SfStreamSoundDeclContainsCastB8 ds := by
  obtain ⟨budSub, bud, oc, lkenv, env, hwf, htr, hfr, hle, _, _, _, _, _, hcont⟩ := h
  exact ⟨budSub, bud, oc, lkenv, env, hwf, htr, hfr, hle,
    fun hF => wfStd3CastB_consistent_bounded hwf hF, hcont⟩

private theorem wit_ne_str1 (a b : String) (h : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := fun he =>
  h (String.toUTF8_toList_inj (by
    have h0 := congrArg (fun n => match n with | .str _ s => s | _ => []) he
    simpa [lkStrName1] using h0))

private theorem wit_ne_str1_str2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := fun he => by
  have h0 := congrArg (fun n => match n with | .str p _ => p | _ => .anonymous) he
  simp [lkStrName1, lkStrName2] at h0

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

private theorem witOk_idProp_pair :
    witOk [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl] false false false
      [lkStrName1 "idProp", lkStrName1 "idPropThm"] := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hAl0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := envFreshAligned_empty
  have hRef0 : LkEnvDataReflectsLkEnv (fun _ => none) LkDecodeEnvData.empty {} :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hGate1 : LkDeclStd3GateOk (fun _ => none) LkDecodeEnvData.empty v2IndObsIdPropDecl :=
    ⟨rfl, ⟨wit_ne_str1 "idProp" "Quot" (by decide), wit_ne_str1_str2 "idProp" "Quot" "mk",
      wit_ne_str1_str2 "idProp" "Quot" "lift", wit_ne_str1_str2 "idProp" "Quot" "ind"⟩,
     ⟨wit_ne_str1 "idProp" "Eq" (by decide), wit_ne_str1 "idProp" "Iff" (by decide),
      wit_ne_str1 "idProp" "Nonempty" (by decide), wit_ne_str1 "idProp" "False" (by decide)⟩⟩
  have hPol1 : Std3DeclPolicy Spec.VEnv.empty {} v2IndObsIdPropDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate1 hRef0 (fun _ _ h => by cases h)
  let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
  let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
  let nm1 := lkNameToVName v2IndObsIdPropVal.toConstantVal.name
  let env1 := (Spec.VEnv.empty.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
    ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
  have hStep1 := ad_addDeclCastB_defn8 (budSub := VBudget.empty) (bud := VBudget.empty)
    (env := Spec.VEnv.empty) (oc := fun _ _ _ _ _ _ => False) (nm := nm1) (uv := 0) (ty' := ty1')
    (val' := val1') (okVal := tcOkVal3) hTr0.wf_cast.sub_le rfl (hPol1.2 ty1' val1')
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩
    rfl rfl (fun _ _ _ => .lamDF (u := .succ .zero) (by simp [VLevel.eval])
      (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])) (.bvar .zero))
  have hoc1Eq : (fun I np ni nf nrecs curIdx =>
      (fun _ _ _ _ _ _ => False) I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.defn nm1 0 ty1' val1') I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf1 : WFStd3CastB (fun k => k ≤ 8) (budDefn8Sub VBudget.empty nm1 0 ty1' val1' tcOkVal3)
      (budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3) env1 (fun _ _ _ _ _ _ => False) :=
    hoc1Eq ▸ WFStd3CastB.decl hTr0.wf_cast hStep1
  have hle1 := hStep1.le
  let lke1 : LkEnv :=
    { ({} : LkEnv) with constants := [(v2IndObsIdPropVal.toConstantVal.name,
        .defnInfo v2IndObsIdPropVal)] }
  have hAdd1 : ({} : LkEnv).addConst (.defnInfo v2IndObsIdPropVal) = some lke1 := rfl
  have hTr1 := trEnvCastB_addConst_cic hTr0 hwf1 hle1 hAdd1 List.nodup_nil
    (.forallE (.sort rfl) (.sort rfl))
    (by simp only [env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal]; rw [ite_eq_left rfl]; rfl)
    (fun dv0 hci _ => by
      injection hci with hEq; subst hEq; exact ⟨val1', .lam (.sort rfl) (.bvar rfl), Or.inr rfl⟩)
  have hAl1 : EnvFreshAligned lke1 env1 := envFreshAligned_addDefn hAl0 hAdd1
  have hNe12 : v2IndObsIdPropVal.toConstantVal.name ≠ v2IndObsIdPropThmVal.toConstantVal.name :=
    wit_ne_str1 "idProp" "idPropThm" (by decide)
  have hFresh2Lk : lke1.find? v2IndObsIdPropThmVal.toConstantVal.name = none := by
    simp [lke1, LkEnv.find?, beq_iff_eq, hNe12]
  have hFresh2V := hAl1 _ hFresh2Lk
  have hRef1 : LkEnvDataReflectsLkEnv (fun _ => none) LkDecodeEnvData.empty lke1 :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hGate2 : LkDeclStd3GateOk (fun _ => none) LkDecodeEnvData.empty v2IndObsIdPropThmDecl :=
    ⟨⟨wit_ne_str1 "idPropThm" "Quot" (by decide), wit_ne_str1_str2 "idPropThm" "Quot" "mk",
      wit_ne_str1_str2 "idPropThm" "Quot" "lift", wit_ne_str1_str2 "idPropThm" "Quot" "ind"⟩,
     ⟨wit_ne_str1 "idPropThm" "Eq" (by decide), wit_ne_str1 "idPropThm" "Iff" (by decide),
      wit_ne_str1 "idPropThm" "Nonempty" (by decide), wit_ne_str1 "idPropThm" "False" (by decide)⟩⟩
  have hPol2 : Std3DeclPolicy env1 lke1 v2IndObsIdPropThmDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate2 hRef1 (fun _ _ h => by cases h)
  let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
  let val2' : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
  let nm2 := lkNameToVName v2IndObsIdPropThmVal.toConstantVal.name
  let bS1 := budDefn8Sub VBudget.empty nm1 0 ty1' val1' tcOkVal3
  let b1 := budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3
  let env2 := env1.addConstRaw nm2 ⟨0, ty2'⟩
  have hStep2 : AddDeclCastB (fun k => k ≤ 8) bS1 b1 env1 (fun _ _ _ _ _ _ => False)
      (.thm nm2 0 ty2' val2') (budThm8 bS1 nm2 tcOkVal3) (budThm8 b1 nm2 tcOkVal3) env2 :=
    .thm hFresh2V (hPol2 ty2' val2')
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.one_lt_two⟩⟩⟩
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.zero_lt_two⟩⟩⟩ rfl rfl
      (by funext c us; simp only [budThm8]; split
          · rfl
          · exact congrFun (congrFun hwf1.sub_le.1 c) us) hwf1.sub_le.2
      (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ _ =>
        .lamDF (u := .succ .zero) (by simp [VLevel.eval])
          (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
          (.lamDF (u := .zero) (by simp [VLevel.eval]) (.bvar .zero) (.bvar .zero)))
  have hoc2Eq : (fun I np ni nf nrecs curIdx =>
      (fun _ _ _ _ _ _ => False) I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.thm nm2 0 ty2' val2') I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf2 : WFStd3CastB (fun k => k ≤ 8) (budThm8 bS1 nm2 tcOkVal3) (budThm8 b1 nm2 tcOkVal3)
      env2 (fun _ _ _ _ _ _ => False) := hoc2Eq ▸ WFStd3CastB.decl hwf1 hStep2
  have hle2 := hStep2.le
  let lke2 : LkEnv :=
    { lke1 with constants := (v2IndObsIdPropThmVal.toConstantVal.name,
        .thmInfo v2IndObsIdPropThmVal) :: lke1.constants }
  have hAdd2 : lke1.addConst (.thmInfo v2IndObsIdPropThmVal) = some lke2 := by
    simp [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal, hFresh2Lk,
      lke2]
  have hTr2 := trEnvCastB_addConst_cic hTr1 hwf2 hle2 hAdd2 List.nodup_nil
    (.forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl)))
    (by simp only [env2, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal]
        rw [ite_eq_left rfl]; rfl)
    (fun _ hc => by cases hc)
  have hAl2 : EnvFreshAligned lke2 env2 := envFreshAligned_addConstRaw hAl1 hAdd2
  have hNotMem2 : ∀ nm, nm ∉ [lkStrName1 "idProp", lkStrName1 "idPropThm"] →
      lke2.find? nm = none := by
    intro nm hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
    have h1 : (lkStrName1 "idPropThm" == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnm.2)
    have h2 : (lkStrName1 "idProp" == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnm.1)
    simp [lke2, lke1, LkEnv.find?, v2IndObsIdPropVal, v2IndObsIdPropThmVal, h1, h2]
  have hCL1 : LkEnvContainsDecl lke2 v2IndObsIdPropDecl :=
    lkEnvContainsDecl_mono_of_vEnv_le hTr1 hle2 hAl2
      (lkEnvContainsDecl_defn_of_addConst hAdd1)
  have hCL2 : LkEnvContainsDecl lke2 v2IndObsIdPropThmDecl :=
    lkEnvContainsDecl_thm_of_addConst hAdd2
  refine ⟨budThm8 bS1 nm2 tcOkVal3, budThm8 b1 nm2 tcOkVal3, (fun _ _ _ _ _ _ => False),
    lke2, env2, hwf2, hTr2, hAl2, Spec.VEnv.le_trans hle1 hle2, rfl,
    (fun h => by cases h),
    (fun _ => hNotMem2 _ (wit_not_mem (by t_kernel_rfl))),
    (fun h => by cases h), hNotMem2, ?_⟩
  intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨hCL1, lkEnvContainsDecl_to_vEnv hTr2 hCL1⟩
  · exact ⟨hCL2, lkEnvContainsDecl_to_vEnv hTr2 hCL2⟩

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
    {used : List LkName} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hfr : EnvFreshAligned lkenv env) (hle0 : Spec.VEnv.empty.LE env)
    (hqi0 : lkenv.quotInit = false)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRf0 : v2MiqNoEqReflInv hasEqRefl lkenv)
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
      (hasEq || v2MiqIsCanonEqDecl d) (newNames ++ used) := by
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
  obtain ⟨budSub', bud', oc', lkenvC', env', hwf', htr', hRel', hFrC', hle', hLkI, hVI, hNat'⟩ :=
    v2Miq_indStep_canonicalize htr (v2MiqLkEnvRel_refl lkenv) hfr hNat0 hLpsNd hS1 hS2 hS3 hS6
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
    Spec.VEnv.le_trans hle0 hle', hRel'.1.symm.trans hqi0, hNatC', hNoRf', hEqC', hUnused', ?_⟩
  intro d0 hd0
  rw [List.mem_append, List.mem_singleton] at hd0
  rcases hd0 with hOld | rfl
  · obtain ⟨hCLo, hCVo⟩ := hCont0 d0 hOld
    exact ⟨lkEnvContainsDecl_mono_of_vEnv_le htr hle' hFrC' hCLo,
      vEnvContainsDecl_mono_le hle' hCVo⟩
  · exact ⟨hLkI, hVI⟩

private theorem witOk_finish_quot {ds : List LkDecl} {hasNat hasEqRefl : Bool}
    {used : List LkName} (hW : witOk ds hasNat hasEqRefl true used)
    (hNoQ : lkStrName1 "Quot" ∉ used) (hNoQMk : lkStrName2 "Quot" "mk" ∉ used)
    (hNoQLift : lkStrName2 "Quot" "lift" ∉ used) (hNoQInd : lkStrName2 "Quot" "ind" ∉ used) :
    SfStreamSoundDeclContainsCastB8 (ds ++ [.quotDecl]) := by
  obtain ⟨budSub, bud, oc, lkenv, env, hwf, htr, hfr, hle0, hqi0, hNat0, _, hEq0, hUnused0,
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
  obtain ⟨bS', b', oc', lkeC', e', hwf', htr', _, hFrC', hle', hCL', hCV', _⟩ :=
    v2Miq_quotStep_canonicalize htr (v2MiqLkEnvRel_refl lkenv) hfr hNat0 hReflName hReflCtor hqOk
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
    {used : List LkName} {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hW : witOk ds hasNat hasEqRefl hasEq used)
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
    witOk (ds ++ [d]) hasNat hasEqRefl hasEq (newNames ++ used) := by
  obtain ⟨budSub, bud, oc, lkenv, env, _, htr, hfr, hle0, hqi0, hNat0, hNoRf0, hEq0,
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
  have hStep := wit_step_ind_at htr hfr hle0 hqi0 hNat0 hNoRf0 hEq0 hUnused0 hCont0 hLpsNd hCtNd
    hIndNeRec hFreshInd hFreshRec hFreshCt (Or.inl hNoRf) (fun h => by rw [hNoNat] at h; cases h)
    hIndTr hS1 hCtorTr hS3 (fun _ _ _ hOr hF => by rw [hF, hNoEq] at hOr; cases hOr)
  simpa [hNoNat, hNoRf, hNoEq] using hStep

private theorem wit_step_extra {ds : List LkDecl} {hasNat hasEqRefl hasEq : Bool}
    {used : List LkName} {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hW : witOk ds hasNat hasEqRefl hasEq used)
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
      (hasEq || v2MiqIsCanonEqDecl d) (newNames ++ used) := by
  obtain ⟨budSub, bud, oc, lkenv, env, _, htr, hfr, hle0, hqi0, hNat0, hNoRf0, hEq0,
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
  exact wit_step_ind_at htr hfr hle0 hqi0 hNat0 hNoRf0 hEq0 hUnused0 hCont0 hLpsNd hCtNd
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

private theorem wit_step_eq {ds : List LkDecl} {hasNat : Bool} {used : List LkName}
    (hW : witOk ds hasNat false false used)
    (hF1 : lkStrName1 "Eq" ∉ used)
    (hF2 : lkStrName2 "Eq" "rec" ∉ used)
    (hF3 : lkStrName2 "Eq" "refl" ∉ used) :
    witOk (ds ++ [v2MiqEqDecl]) hasNat true true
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

/-! ## 3. Public Constructive `SfBytesSoundDeclContainsCastB8` Witnesses & 0-Hyp Master -/

public section

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on `[Eq.{u}, .quotDecl]`! -/
theorem v2Miq_eqQuot_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2MiqEqQuotLksfBytes := by
  refine ⟨[v2MiqEqDecl, .quotDecl], v2Miq_eqQuot_decode, ?_⟩
  have h1 := wit_step_eq witOk_empty (by simp) (by simp) (by simp)
  exact witOk_finish_quot h1 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on
`[idProp, idPropThm, Eq.{u}, .quotDecl]`! -/
theorem v2Miq_mixedEqQuot_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2MiqMixedEqQuotLksfBytes := by
  refine ⟨[v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2MiqEqDecl, .quotDecl],
    v2Miq_mixedEqQuot_decode, ?_⟩
  have h1 := wit_step_eq witOk_idProp_pair (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
  exact witOk_finish_quot h1 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on
`[False, MyNat, MyList.{u}, Eq.{u}, .quotDecl]` (4 inductives + accepted `.quotDecl`)! -/
theorem v2Miq_multi4EqQuot_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2MiqMulti4EqQuotLksfBytes := by
  refine ⟨[v2All5ZeroHypFalseDecl, v2All5ZeroHypMyNatDecl, v2All5ZeroHypMyListDecl, v2MiqEqDecl,
    .quotDecl], v2Miq_multi4EqQuot_decode, ?_⟩
  have h1 := wit_step_base (lps := []) (np := 0) (lkIt := v2All5ZeroHypFalseIt) witOk_empty
    (by t_kernel_rfl) .nil .nil (wit_name_ne (by t_kernel_rfl)) (by simp) (by simp)
    (fun _ h => by cases h) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  have h2 := wit_step_base (lps := []) (np := 0) (lkIt := v2All5ZeroHypMyNatIt) h1
    (by t_kernel_rfl) .nil (by
      simp only [v2All5ZeroHypMyNatIt, List.map_cons, List.map_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true, List.nodup_nil]
      exact wit_name_ne (by t_kernel_rfl))
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2All5ZeroHypMyNatIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  have h3 := wit_step_base (lps := [lkStrName1 "u"]) (np := 1)
    (lkIt := v2All5ZeroHypWireFlags v2IndTcEngMyListLkIt) h2
    (by t_kernel_rfl) (by simp) (by
      simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, List.map_cons, List.map_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true,
        List.nodup_nil]
      exact wit_name_ne (by t_kernel_rfl))
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  have h4 := wit_step_eq h3 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  exact witOk_finish_quot h4 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on
`[idProp, idPropThm, MyNat, MyList.{u}]` (mixed non-ind + multi-inductive)! -/
theorem v2Miq_mixedMulti2_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2MiqMixedMulti2LksfBytes := by
  refine ⟨[v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2All5ZeroHypMyNatDecl,
    v2All5ZeroHypMyListDecl], v2Miq_mixedMulti2_decode, ?_⟩
  have h1 := wit_step_base (lps := []) (np := 0) (lkIt := v2All5ZeroHypMyNatIt) witOk_idProp_pair
    (by t_kernel_rfl) .nil (by
      simp only [v2All5ZeroHypMyNatIt, List.map_cons, List.map_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true, List.nodup_nil]
      exact wit_name_ne (by t_kernel_rfl))
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2All5ZeroHypMyNatIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  have h2 := wit_step_base (lps := [lkStrName1 "u"]) (np := 1)
    (lkIt := v2All5ZeroHypWireFlags v2IndTcEngMyListLkIt) h1
    (by t_kernel_rfl) (by simp) (by
      simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, List.map_cons, List.map_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true,
        List.nodup_nil]
      exact wit_name_ne (by t_kernel_rfl))
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  exact witOk_to_sound h2

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on
`[False, Nat, String, ByteArray, Eq.{u}]` (exact 5-inductive `bs_kissat` core)! -/
theorem v2Miq_kissatCore5_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2MiqKissatCore5LksfBytes := by
  refine ⟨[v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2MiqByteArrayDecl, v2MiqEqDecl],
    v2Miq_kissatCore5_decode, ?_⟩
  have h1 := wit_step_base (lps := []) (np := 0) (lkIt := v2All5ZeroHypFalseIt) witOk_empty
    (by t_kernel_rfl) .nil .nil (wit_name_ne (by t_kernel_rfl)) (by simp) (by simp)
    (fun _ h => by cases h) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  have h2 := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqNatIt) h1
    (by t_kernel_rfl) .nil (by
      simp only [v2MiqNatIt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, and_true, List.nodup_nil]
      exact wit_name_ne (by t_kernel_rfl))
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2MiqNatIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by rw [hF] at hOr; cases hOr)
  dsimp only at h2
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqNatIt] false) = true by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
    Bool.false_or, Bool.or_false] at h2
  have h3 := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqStringIt) h2
    (by t_kernel_rfl) .nil (by simp [v2MiqStringIt])
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2MiqStringIt, List.mem_singleton] at hc; subst hc
      exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
        wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by rw [hF] at hOr; cases hOr)
  dsimp only at h3
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    Bool.or_false] at h3
  have h4 := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqByteArrayIt) h3
    (by t_kernel_rfl) .nil (by simp [v2MiqByteArrayIt])
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2MiqByteArrayIt, List.mem_singleton] at hc; subst hc
      exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
        wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by rw [hF] at hOr; cases hOr)
  dsimp only at h4
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by
      t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by t_kernel_rfl,
    Bool.or_false] at h4
  have h5 := wit_step_eq h4 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  exact witOk_to_sound h5

/-- Constructive `SfBytesSoundDeclContainsCastB8` witness on
`[False, Nat, String, ByteArray, Eq.{u}, .quotDecl]` (`bs_kissat` core + accepted `.quotDecl`)! -/
theorem v2Miq_kissatCore5Quot_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2MiqKissatCore5QuotLksfBytes := by
  refine ⟨[v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2MiqByteArrayDecl, v2MiqEqDecl,
    .quotDecl], v2Miq_kissatCore5Quot_decode, ?_⟩
  have h1 := wit_step_base (lps := []) (np := 0) (lkIt := v2All5ZeroHypFalseIt) witOk_empty
    (by t_kernel_rfl) .nil .nil (wit_name_ne (by t_kernel_rfl)) (by simp) (by simp)
    (fun _ h => by cases h) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
  have h2 := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqNatIt) h1
    (by t_kernel_rfl) .nil (by
      simp only [v2MiqNatIt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, and_true, List.nodup_nil]
      exact wit_name_ne (by t_kernel_rfl))
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2MiqNatIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
          wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by rw [hF] at hOr; cases hOr)
  dsimp only at h2
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqNatIt] false) = true by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqNatIt] false) = false by t_kernel_rfl,
    Bool.false_or, Bool.or_false] at h2
  have h3 := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqStringIt) h2
    (by t_kernel_rfl) .nil (by simp [v2MiqStringIt])
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2MiqStringIt, List.mem_singleton] at hc; subst hc
      exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
        wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by rw [hF] at hOr; cases hOr)
  dsimp only at h3
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqStringIt] false) = false by t_kernel_rfl,
    Bool.or_false] at h3
  have h4 := wit_step_extra (lps := []) (np := 0) (lkIt := v2MiqByteArrayIt) h3
    (by t_kernel_rfl) .nil (by simp [v2MiqByteArrayIt])
    (wit_name_ne (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (fun c hc => by
      simp only [v2MiqByteArrayIt, List.mem_singleton] at hc; subst hc
      exact ⟨wit_not_mem (by t_kernel_rfl), wit_name_ne (by t_kernel_rfl),
        wit_name_ne (by t_kernel_rfl)⟩)
    (Or.inl (by t_kernel_rfl)) (fun _ _ _ _ hOr hF => by rw [hF] at hOr; cases hOr)
  dsimp only at h4
  rw [show v2MiqIsCanonNatDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by t_kernel_rfl,
    show v2MiqDeclDeclaresEqRefl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by
      t_kernel_rfl,
    show v2MiqIsCanonEqDecl (.inductDecl [] 0 [v2MiqByteArrayIt] false) = false by t_kernel_rfl,
    Bool.or_false] at h4
  have h5 := wit_step_eq h4 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl))
  exact witOk_finish_quot h5 (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))
    (wit_not_mem (by t_kernel_rfl)) (wit_not_mem (by t_kernel_rfl))

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis Arch-Free Soundness + Domain Master Witness
(`v2Miq_archFree_sound_zero_hyp_witness`, `raw & whnf isForall = false`):**
certifies (with ZERO binders!) BOTH domain membership in
`lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes` AND constructive
`SfBytesSoundDeclContainsCastB8` on:
- `[Eq.{u}, .quotDecl]` (genuinely accepted `.quotDecl`),
- `[idProp, idPropThm, Eq.{u}, .quotDecl]` (mixed non-ind + `Eq.{u}` + accepted `.quotDecl`),
- `[False, MyNat, MyList.{u}, Eq.{u}, .quotDecl]` (4 inductives + accepted `.quotDecl`),
- `[idProp, idPropThm, MyNat, MyList.{u}]` (mixed non-ind + multi-inductive),
- `[False, Nat, String, ByteArray, Eq.{u}]` (5-inductive `bs_kissat` core),
- `[False, Nat, String, ByteArray, Eq.{u}, .quotDecl]` (`bs_kissat` core + accepted `.quotDecl`),
plus domain membership on `[.quotDecl]` without `Eq` (safely rejected)! -/
theorem v2Miq_archFree_sound_zero_hyp_witness :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqEqQuotLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2MiqEqQuotLksfBytes ∧
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqMixedEqQuotLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2MiqMixedEqQuotLksfBytes ∧
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqMulti4EqQuotLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2MiqMulti4EqQuotLksfBytes ∧
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqMixedMulti2LksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2MiqMixedMulti2LksfBytes ∧
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqKissatCore5LksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2MiqKissatCore5LksfBytes ∧
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqKissatCore5QuotLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2MiqKissatCore5QuotLksfBytes ∧
    sfDecodeFilePure v2MiqQuotNoEqLksfBytes = some [.quotDecl] ∧
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqQuotNoEqLksfBytes] = true :=
  ⟨v2Miq_eqQuot_dom, v2Miq_eqQuot_sound_constructive,
   v2Miq_mixedEqQuot_dom, v2Miq_mixedEqQuot_sound_constructive,
   v2Miq_multi4EqQuot_dom, v2Miq_multi4EqQuot_sound_constructive,
   v2Miq_mixedMulti2_dom, v2Miq_mixedMulti2_sound_constructive,
   v2Miq_kissatCore5_dom, v2Miq_kissatCore5_sound_constructive,
   v2Miq_kissatCore5Quot_dom, v2Miq_kissatCore5Quot_sound_constructive,
   v2Miq_quotNoEq_decode, v2Miq_quotNoEq_dom⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2Miq_archFree_sound_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2Miq_archFree_sound_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2Miq_archFree_sound_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2MultiIndQuotWit OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2Miq_eqQuot_sound_constructive
#assert_std3 v2Miq_mixedEqQuot_sound_constructive
#assert_std3 v2Miq_multi4EqQuot_sound_constructive
#assert_std3 v2Miq_mixedMulti2_sound_constructive
#assert_std3 v2Miq_kissatCore5_sound_constructive
#assert_std3 v2Miq_kissatCore5Quot_sound_constructive
#assert_std3 v2Miq_archFree_sound_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotWit
