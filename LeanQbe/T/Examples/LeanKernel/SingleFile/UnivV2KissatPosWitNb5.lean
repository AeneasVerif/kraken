/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5Env
import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitnessLk
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Kissat `V2Nb5EnvPinnedFaithfulB8` (`SingleFile/UnivV2KissatPosWitNb5`)

Architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, **ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) faithfulness and
positive `v2Nb5_cb_sound_bvSolve_bounded8` (`= 20#64`) layer over `UnivV2KissatPosWitNb5Env`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.Spec
open Accel.Qbe3WpKernelSound Accel.Qbe3WpKernelWitness Accel.Qbe3WpKernelWitnessLk
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2KissatPosWitNb5Env

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatPosWitNb5 leaked arch imports: {arch.toList}"

public section

private theorem beta_nd {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {A b a B : VExpr} {u : VLevel}
    (hIn : u.eval v ≤ 8)
    (hA : HasTypeB (fun k => k ≤ 8) bud env U v Γ A (.sort u))
    (hb : HasTypeB (fun k => k ≤ 8) bud env U v (A :: Γ) b B)
    (ha : HasTypeB (fun k => k ≤ 8) bud env U v Γ a A)
    (hB : B.ClosedN 0 := by exact (VExpr.wf_of_wfBool (U := 0) (n := 0) (by decide)).2) :
    IsDefEqB (fun k => k ≤ 8) bud env U v Γ (.app (.lam A b) a) (b.inst a 0) B := by
  have h := IsDefEqB.beta hIn hA hb ha
  rwa [vExpr_inst_closedN hB a] at h

private def v2OversizeBA : ByteArray :=
  ByteArray.mk (Array.replicate (qbe3MaxBytes + 1) 0)

private theorem v2OversizeBA_size : v2OversizeBA.size = qbe3MaxBytes + 1 := by
  simp [v2OversizeBA, ByteArray.size]

private theorem v2OversizeBA_beq_empty : (v2OversizeBA == ByteArray.empty) = false := by
  cases h : (v2OversizeBA == ByteArray.empty) with
  | false => rfl
  | true =>
    have hs := congrArg ByteArray.size (beq_iff_eq.mp h)
    rw [v2OversizeBA_size] at hs; change _ = 0 at hs; omega

private theorem isDefEqB_tag1_gen {bud : VBudget} {env : Spec.VEnv}
    (hle : envQbe3Witness.LE env) (hble : budQbe3Witness8.LE bud)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {tagNm : VName}
    (hd : envQbe3Witness.defeqs ⟨0, .const tagNm [], vQbe3TagVal, vQbe3TagType⟩)
    (hok : budQbe3Witness8.okDefEq ⟨0, .const tagNm [], vQbe3TagVal, vQbe3TagType⟩ [])
    (b : Bool) (P : VExpr) (hP : HasTypeB (fun k => k ≤ 8) bud env U v Γ P (.sort .zero)) :
    IsDefEqB (fun k => k ≤ 8) bud env U v Γ
      (.app (.app (.const tagNm []) (vBoolCtor b)) P) (vBoolCtor b) (.const vNameBool []) := by
  have hC := qbe3Base_consts hle hble
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (.const vNameBool [])
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  have hPr : ∀ Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (.sort .zero) (.sort (.succ .zero)) :=
    fun _ => .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
  have hbTy : ∀ Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (vBoolCtor b) (.const vNameBool []) :=
    fun _ => by
      cases b with
      | false => exact hasTypeB_const0 hC.2.2.2.2.1.1 hC.2.2.2.2.1.2
      | true => exact hasTypeB_const0 hC.2.2.2.2.2.1.1 hC.2.2.2.2.2.1.2
  have h1 := IsDefEqB.appDF (isDefEqB_delta0 (U := U) (v := v) (Γ := Γ)
    (hle.2 _ hd) (hble.2 _ _ hok)) (hbTy Γ)
  have h2 := IsDefEqB.beta (by simp [VLevel.eval]) (hB Γ)
    (.lamDF (by simp [VLevel.eval]) (hPr _) (.bvar (.succ .zero))) (hbTy Γ)
  have hinst : (VExpr.lam (.sort .zero) (.bvar 1)).inst (vBoolCtor b) 0 =
      .lam (.sort .zero) (vBoolCtor b) := by cases b <;> rfl
  have h3 := IsDefEqB.appDF (by simpa [hinst, VExpr.inst] using IsDefEqB.trans h1 h2) hP
  have h4 := IsDefEqB.beta (by simp [VLevel.eval]) (hPr Γ) (hbTy _) hP
  have hinst2 : (vBoolCtor b).inst P 0 = vBoolCtor b := by cases b <;> rfl
  have htr := IsDefEqB.trans h3 h4
  simpa [hinst2, VExpr.inst] using htr

private theorem v2_qbe3Sing_uninhabited_of_false {H : SemHierarchy.{10} (fun k => k ≤ 8)}
    {M : ConstInterp H}
    (hM : EnvModel H budV2Nb5Kissat8 envV2Nb5Kissat M) (hCanEq : HasCanonicalEq H M)
    {c0 c1 c2 c3 c4 : Bool}
    (hnot : ¬ (c0 = true ∧ c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true)) :
    ¬ ∃ w, H.mem w (H.car (evalExpr H M (fun _ => 0) []
      (VExpr.apps (.const vNameQbe3Sing [])
        [vBoolCtor c0, vBoolCtor c1, vBoolCtor c2, vBoolCtor c3, vBoolCtor c4]))) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hMQ : EnvModel H budQbe3Witness8 envQbe3Witness M :=
    { consts_ok := fun c ci us hc hl hok =>
        hM.consts_ok c ci us (hExt.2.1.1 _ _ hc) hl (hExt.2.2.1 _ _ hok)
    , defeqs_ok := fun df us hd hl hok =>
        hM.defeqs_ok df us (hExt.2.1.2 _ hd) hl (hExt.2.2.2 _ _ hok) }
  let emptyMod : Module := { fns := [], externs := [], exits := [] }
  let m' : Module := if c0 then qbe3Ret42Mod else emptyMod
  let s' : Sym := if c1 then "qbe3_ret42" else ""
  let a0' : ByteArray := if c2 then ByteArray.empty else v2OversizeBA
  let a1' : ByteArray := if c3 then ByteArray.empty else v2OversizeBA
  let a2' : ByteArray := if c4 then ByteArray.empty else v2OversizeBA
  have hwfM' : ModuleWf m' := by
    dsimp only [m']; split
    · exact moduleWf_of_moduleOk qbe3Ret42Mod_moduleOk
    · exact fun _ hf => by cases hf
  have hNotSing : ¬ Qbe3WpSingleton m' s' a0' a1' a2' := by
    rintro ⟨out, _, _, hfit, _, body, _, hmem, _⟩
    cases hc0 : c0 with
    | false => simp [m', hc0, emptyMod] at hmem
    | true => cases hc1 : c1 with
      | false =>
        simp [m', s', hc0, hc1, qbe3Ret42Mod] at hmem
        have hnm := congrArg Fn.name hmem; cases hnm
      | true => cases hc2 : c2 with
        | false => simp [a0', hc2, v2OversizeBA_size] at hfit; omega
        | true => cases hc3 : c3 with
          | false => simp [a1', hc3, v2OversizeBA_size] at hfit; omega
          | true => cases hc4 : c4 with
            | false => simp [a2', hc4, v2OversizeBA_size] at hfit; omega
            | true => exact hnot ⟨hc0, hc1, hc2, hc3, hc4⟩
  have hC0 := qbe3Base_consts (VEnv.le_refl envQbe3Witness) (budLe_refl budQbe3Witness8)
  have hAllEq : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec m' s' a0' a1' a2')
      (VExpr.apps (.const vNameQbe3Sing [])
        [vBoolCtor c0, vBoolCtor c1, vBoolCtor c2, vBoolCtor c3, vBoolCtor c4]) (.sort .zero) := by
    have hc0E : isRet42Mod m' = c0 := by
      cases c0 with
      | false => change isRet42Mod emptyMod = false; decide
      | true => exact isRet42Mod_self
    have hc1E : (s' == "qbe3_ret42") = c1 := by cases c1 <;> simp [s']
    have hc2E : (a0' == ByteArray.empty) = c2 := by cases c2 <;> simp [a0', v2OversizeBA_beq_empty]
    have hc3E : (a1' == ByteArray.empty) = c3 := by cases c3 <;> simp [a1', v2OversizeBA_beq_empty]
    have hc4E : (a2' == ByteArray.empty) = c4 := by cases c4 <;> simp [a2', v2OversizeBA_beq_empty]
    have ha : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] _ _
        (.sort .zero) := appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd
      (hasTypeB_const0 hC0.2.2.2.2.2.2.2.2.1 hC0.2.2.2.2.2.2.2.2.2)
      (isDefEqB_tag1_gen (VEnv.le_refl _) (budLe_refl _) envQbe3Witness_defeq_modTag
        budQbe3Witness8_okDefEq_modTag c0 (vModPayloadProp m')
        (hasTypeB_vModPayloadProp (VEnv.le_refl _) (budLe_refl _) m')))
      (isDefEqB_tag1_gen (VEnv.le_refl _) (budLe_refl _) envQbe3Witness_defeq_valTag
        budQbe3Witness8_okDefEq_valTag c1 (vSymProp s')
        (v2_vNatProp_ty (VEnv.le_refl _) (budLe_refl _) _ [])))
      (isDefEqB_tag1_gen (VEnv.le_refl _) (budLe_refl _) envQbe3Witness_defeq_valTag
        budQbe3Witness8_okDefEq_valTag c2 (vBytesProp a0')
        (v2_vNatProp_ty (VEnv.le_refl _) (budLe_refl _) _ [])))
      (isDefEqB_tag1_gen (VEnv.le_refl _) (budLe_refl _) envQbe3Witness_defeq_valTag
        budQbe3Witness8_okDefEq_valTag c3 (vBytesProp a1')
        (v2_vNatProp_ty (VEnv.le_refl _) (budLe_refl _) _ [])))
      (isDefEqB_tag1_gen (VEnv.le_refl _) (budLe_refl _) envQbe3Witness_defeq_valTag
        budQbe3Witness8_okDefEq_valTag c4 (vBytesProp a2')
        (v2_vNatProp_ty (VEnv.le_refl _) (budLe_refl _) _ []))
    simpa [vMkQbe3WpSingletonApp, qbe3ConcreteSyntaxCodec, vNameQbe3Sing, vNameQbe3ModTag,
      vNameQbe3ValTag, VExpr.apps, hc0E, hc1E, hc2E, hc3E, hc4E] using ha
  have hS := (hAllEq.sound nv_envQbe3Witness_wfStd3B8.closed hMQ .nil).2.2
  simp only [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] at hS
  intro hEx
  rw [← (H.sEq_USetoid.mp hS).2] at hEx
  exact nv_envQbe3Witness_faithful_bounded8.singleton_uninhabited_of_not
    nv_envQbe3Witness_wfStd3B8.closed hMQ hCanEq m' s' a0' a1' a2' hwfM' hNotSing hEx

private theorem isDefEqB_v2_tag3_sel {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (t0 t1 t2 : Bool) (P : VExpr) (idx : Nat) (hidx : idx < 3)
    (hP : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ P (.sort .zero)) :
    IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (.app (VExpr.apps (.const vNameV2Tag3 []) [vBoolCtor t0, vBoolCtor t1, vBoolCtor t2, P])
        (vV2Sel idx))
      (vBoolCtor (match idx with | 2 => t0 | 1 => t1 | _ => t2)) (.const vNameBool []) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  let b := VExpr.const vNameBool []
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' b
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  have hPr : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' (.sort .zero)
      (.sort (.succ .zero)) := fun _ =>
    .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
  have hBt : ∀ (c : Bool) Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (vBoolCtor c) b := fun c _ => by
    cases c with
    | false => exact hasTypeB_const0 hC.2.2.2.2.1.1 hC.2.2.2.2.1.2
    | true => exact hasTypeB_const0 hC.2.2.2.2.2.1.1 hC.2.2.2.2.2.1.2
  have hDf : envV2Nb5Kissat.defeqs ⟨0, .const vNameV2Tag3 [], vV2Tag3Val, vV2Tag3Type⟩ :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
  have hOk : budV2Nb5Kissat8.okDefEq ⟨0, .const vNameV2Tag3 [], vV2Tag3Val, vV2Tag3Type⟩ [] := by
    have hne : ∀ c : VName, c ≠ vNameV2Tag3 → ∀ r t,
        (⟨0, .const vNameV2Tag3 [], vV2Tag3Val, vV2Tag3Type⟩ : VDefEq) ≠ ⟨0, .const c [], r, t⟩ :=
      fun c hc _ _ heq => by
        have h1 := congrArg VDefEq.lhs heq; injection h1 with hnm _; exact hc hnm.symm
    exact Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
      Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
        Or.inr ⟨hne _ (VName.appendStr_ne_of_ne (by decide)) _ _,
          Or.inr ⟨hne _ (VName.appendStr_ne_of_ne (by decide)) _ _, Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩
  have hkTy : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (.forallE b (.forallE b (.forallE b b))) (.sort (.succ .zero)) := fun _ =>
    hasTypeB_forall_s1 (hB _) (hasTypeB_forall_s1 (hB _) (hasTypeB_forall_s1 (hB _) (hB _)))
  have hIB : ∀ (c : Bool) e k, (vBoolCtor c).inst e k = vBoolCtor c :=
    fun c _ _ => by cases c <;> rfl
  have hLB : ∀ (c : Bool) n k, (vBoolCtor c).liftN n k = vBoolCtor c :=
    fun c _ _ => by cases c <;> rfl
  have hSel := hasTypeB_vV2Sel hExt.2.1 hExt.2.2 (U := U) (v := v) (Γ := Γ) hidx
  have hs1 := IsDefEqB.trans (appDF_nd (isDefEqB_delta0 hDf hOk) (hBt t0 Γ))
    (beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.lamDF (by simp [VLevel.eval]) (hPr _) (.lamDF (by simp [VLevel.eval]) (hkTy _)
          (appDF_nd (appDF_nd (appDF_nd (.bvar .zero) (.bvar (.succ (.succ (.succ (.succ .zero))))))
            (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero)))))))) (hBt t0 Γ))
  have hs2 := IsDefEqB.trans (appDF_nd (by
      simpa [VExpr.inst, VExpr.liftN, hIB, hLB, VExpr.apps, vV2T3, b] using hs1) (hBt t1 Γ))
    (beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hPr _)
        (.lamDF (by simp [VLevel.eval]) (hkTy _)
          (appDF_nd (appDF_nd (appDF_nd (.bvar .zero) (hBt t0 _))
            (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))))) (hBt t1 Γ))
  have hs3 := IsDefEqB.trans (appDF_nd (by
      simpa [VExpr.inst, VExpr.liftN, hIB, hLB, VExpr.apps, vV2T3, b] using hs2) (hBt t2 Γ))
    (beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hPr _) (.lamDF (by simp [VLevel.eval]) (hkTy _)
        (appDF_nd (appDF_nd (appDF_nd (.bvar .zero) (hBt t0 _)) (hBt t1 _))
          (.bvar (.succ (.succ .zero)))))) (hBt t2 Γ))
  have hs4 := IsDefEqB.trans (appDF_nd (by
      simpa [VExpr.inst, VExpr.liftN, hIB, hLB, VExpr.apps, vV2T3, b] using hs3) hP)
    (beta_nd (by simp [VLevel.eval]) (hPr Γ)
      (.lamDF (by simp [VLevel.eval]) (hkTy _)
        (appDF_nd (appDF_nd (appDF_nd (.bvar .zero) (hBt t0 _)) (hBt t1 _)) (hBt t2 _))) hP)
  have hs5 := IsDefEqB.trans (appDF_nd (by
      simpa [VExpr.inst, VExpr.liftN, hIB, hLB, VExpr.apps, vV2T3, b] using hs4) hSel)
    (beta_nd (by simp [VLevel.eval]) (hkTy Γ)
      (appDF_nd (appDF_nd (appDF_nd (.bvar .zero) (hBt t0 _)) (hBt t1 _)) (hBt t2 _)) hSel)
  have hToSel : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (.app (VExpr.apps (.const vNameV2Tag3 []) [vBoolCtor t0, vBoolCtor t1, vBoolCtor t2, P])
        (vV2Sel idx))
      (VExpr.apps (vV2Sel idx) [vBoolCtor t0, vBoolCtor t1, vBoolCtor t2]) b := by
    simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hIB, hLB, VExpr.apps, b] using hs5
  -- Reduce `(vV2Sel idx) t0 t1 t2` by 3 betas
  match idx, hidx with
  | 2, _ =>
    have hb0 := beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.bvar (.succ (.succ .zero))))) (hBt t0 Γ)
    have hb1 := beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (hBt t0 _)) (hBt t1 Γ)
    have hb2 := beta_nd (by simp [VLevel.eval]) (hB Γ) (hBt t0 _) (hBt t2 Γ)
    exact .trans hToSel (.trans (appDF_nd (.trans (appDF_nd (by
        simpa [vV2Sel, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hIB, hLB, b] using hb0)
      (hBt t1 Γ)) (by simpa [VExpr.inst, VExpr.liftN, hIB, hLB, b] using hb1)) (hBt t2 Γ))
      (by simpa [VExpr.inst, VExpr.liftN, hIB, hLB, b] using hb2))
  | 1, _ =>
    have hb0 := beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.bvar (.succ .zero)))) (hBt t0 Γ)
    have hb1 := beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.bvar (.succ .zero))) (hBt t1 Γ)
    have hb2 := beta_nd (by simp [VLevel.eval]) (hB Γ) (hBt t1 _) (hBt t2 Γ)
    exact .trans hToSel (.trans (appDF_nd (.trans (appDF_nd (by
        simpa [vV2Sel, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hIB, hLB, b] using hb0)
      (hBt t1 Γ)) (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hIB, hLB, b] using hb1))
      (hBt t2 Γ)) (by simpa [VExpr.inst, VExpr.liftN, hIB, hLB, b] using hb2))
  | 0, _ =>
    have hb0 := beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.bvar .zero))) (hBt t0 Γ)
    have hb1 := beta_nd (by simp [VLevel.eval]) (hB Γ)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.bvar .zero)) (hBt t1 Γ)
    have hb2 := beta_nd (by simp [VLevel.eval]) (hB Γ) (.bvar .zero) (hBt t2 Γ)
    exact .trans hToSel (.trans (appDF_nd (.trans (appDF_nd (by
        simpa [vV2Sel, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hIB, hLB, b] using hb0)
      (hBt t1 Γ)) (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hIB, hLB, b] using hb1))
      (hBt t2 Γ)) (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hIB, hLB, b] using hb2))

private theorem isDefEqB_v2_baMk {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {x : VExpr}
    (hx : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ x vV2T3) :
    IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ (vV2BaMkApp x) x vV2T3 := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hDf : envV2Nb5Kissat.defeqs ⟨0, .const vNameV2BaMk [], .lam vV2T3 (.bvar 0),
      .forallE vV2T3 vV2T3⟩ :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  have hOk : budV2Nb5Kissat8.okDefEq ⟨0, .const vNameV2BaMk [], .lam vV2T3 (.bvar 0),
      .forallE vV2T3 vV2T3⟩ [] := by
    have hne : ∀ c : VName, c ≠ vNameV2BaMk → ∀ r t,
        (⟨0, .const vNameV2BaMk [], .lam vV2T3 (.bvar 0), .forallE vV2T3 vV2T3⟩ : VDefEq) ≠
          ⟨0, .const c [], r, t⟩ := fun c hc _ _ heq => by
      have h1 := congrArg VDefEq.lhs heq; injection h1 with hnm _; exact hc hnm.symm
    exact Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
      Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
        Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
          Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
            Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _, Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩⟩
  have htr := IsDefEqB.trans (appDF_nd (isDefEqB_delta0 hDf hOk) hx)
    (by
      have hT3Cl := (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2T3) (by decide)).2
      have hbv : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v (vV2T3 :: Γ)
          (.bvar 0) vV2T3 := by
        have h0 : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v (vV2T3 :: Γ)
            (.bvar 0) (vV2T3.liftN 1 0) := .bvar .zero
        rwa [vExpr_liftN_closedN hT3Cl 1] at h0
      have hb := beta_nd (by simp [VLevel.eval]) (hasTypeB_vV2T3 hExt.2.1 hExt.2.2) hbv hx
      simpa [VExpr.inst, VExpr.liftN_zero] using hb)
  exact htr

private theorem hasTypeB_v2_trStrLit {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (bs : List UInt8) :
    HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ (trStrLit bs)
      (.const vNameNat []) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  have hNatLit : ∀ n, HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (trNatLit n) (.const vNameNat []) := fun n => by
    induction n with
    | zero => exact hasTypeB_const0 hC.2.1.1 hC.2.1.2
    | succ _ ih => exact .appDF (hasTypeB_const0 hC.2.2.1.1 hC.2.2.1.2) ih
  have hCharC : envV2Nb5Kissat.constants vNameChar = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [v2_env_const_skip5 (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide)),
      envK6, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK5, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK4, addPoly1DefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK3, addPoly1DefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK2, addMonoDefnEnv_constants_ne
        (show vNameChar ≠ vNameCharOfNat from VName.mkStr1_ne_mkStr2 _ _ _),
      envK1, addMonoDefnEnv_constants_self]
  have hOfNatC : envV2Nb5Kissat.constants vNameCharOfNat =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameChar [])⟩ := by
    rw [v2_env_const_skip5 (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide)),
      envK6, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK5, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK4, addPoly1DefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK3, addPoly1DefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK2, addMonoDefnEnv_constants_self]
  have hNilC : envV2Nb5Kissat.constants vNameListNil = some ⟨1, vV2ListNilTy⟩ := by
    rw [v2_env_const_skip5 (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide)),
      envK6, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK5, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK4, addPoly1DefnEnv_constants_ne
        (show vNameListNil ≠ vNameListCons from VName.appendStr_ne_of_ne (by decide)),
      envK3, addPoly1DefnEnv_constants_self]
  have hConsC : envV2Nb5Kissat.constants vNameListCons = some ⟨1, vV2ListConsTy⟩ := by
    rw [v2_env_const_skip5 (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide)),
      envK6, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK5, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK4, addPoly1DefnEnv_constants_self]
  have hStrC : envV2Nb5Kissat.constants vNameStringOfList =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [v2_env_const_skip5 (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide))
      (vName_ne_of_root' rfl rfl (by decide)) (vName_ne_of_root' rfl rfl (by decide)),
      envK6, addMonoDefnEnv_constants_ne (vName_ne_of_root' rfl rfl (by decide)),
      envK5, addMonoDefnEnv_constants_self]
  have hOkChar : budV2Nb5Kissat8.okConst vNameChar [] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
        Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
            Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
              Or.inr ⟨VName.mkStr1_ne_mkStr2 _ _ _, Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hOkOfNat : budV2Nb5Kissat8.okConst vNameCharOfNat [] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
        Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
            Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hOkNil : budV2Nb5Kissat8.okConst vNameListNil [0] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
        Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
            Or.inr ⟨VName.appendStr_ne_of_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hOkCons : budV2Nb5Kissat8.okConst vNameListCons [0] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
        Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩
  have hOkStr : budV2Nb5Kissat8.okConst vNameStringOfList [] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
        Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩
  have hCharTy := hasTypeB_const0 (U := U) (v := v) (Γ := Γ) hCharC hOkChar
  have hNil0 : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (.const vNameListNil [.zero]) (.forallE (.sort (.succ .zero)) (.const vNameNat [])) := by
    have h := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budV2Nb5Kissat8)
      (env := envV2Nb5Kissat) (U := U) (v := v) (Γ := Γ) (ls1 := [.zero]) (ls2 := [.zero])
      hNilC rfl rfl (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
      (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hOkNil)
    simpa [HasTypeB, vV2ListNilTy, VExpr.instL, VLevel.inst] using h
  have hCons0 : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (.const vNameListCons [.zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0) (.forallE (.const vNameNat []) (.const vNameNat [])))) := by
    have h := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budV2Nb5Kissat8)
      (env := envV2Nb5Kissat) (U := U) (v := v) (Γ := Γ) (ls1 := [.zero]) (ls2 := [.zero])
      hConsC rfl rfl (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
      (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hOkCons)
    simpa [HasTypeB, vV2ListConsTy, VExpr.instL, VLevel.inst] using h
  have hOfNat : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (.const vNameCharOfNat []) (.forallE (.const vNameNat []) (.const vNameChar [])) :=
    hasTypeB_const0 hOfNatC hOkOfNat
  have hXs : ∀ cps : List Nat,
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
        (cps.foldr (fun cp acc =>
          .app (.app (.app (.const vNameListCons [.zero]) (.const vNameChar []))
            (.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
          (.app (.const vNameListNil [.zero]) (.const vNameChar [])))
        (.const vNameNat []) := fun cps => by
    induction cps with
    | nil => exact appDF_nd hNil0 hCharTy
    | cons cp _ ih =>
      exact appDF_nd (appDF_nd (.appDF hCons0 hCharTy) (appDF_nd hOfNat (hNatLit cp))) ih
  exact appDF_nd (hasTypeB_const0 hStrC hOkStr) (hXs (lkUtf8CodePoints bs))

private theorem hasTypeB_v2_vBytes {U : Nat} {v : Nat → Nat} {Γ : List VExpr} (a : ByteArray) :
    HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (v2KissatQbe3Codec.vBytes a) vV2T3 := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  have hBt : ∀ c : Bool, HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ
      (vBoolCtor c) (.const vNameBool []) := fun c => by
    cases c with
    | false => exact hasTypeB_const0 hC.2.2.2.2.1.1 hC.2.2.2.2.1.2
    | true => exact hasTypeB_const0 hC.2.2.2.2.2.1.1 hC.2.2.2.2.2.1.2
  have hTag3C : envV2Nb5Kissat.constants vNameV2Tag3 = some ⟨0, vV2Tag3Type⟩ := by
    rw [v2_env_const_skip3
      (vName_ne_of_root' (a := vNameV2Tag3) (b := vNameV2EvalNb) rfl rfl (by decide))
      (vName_ne_of_root' (a := vNameV2Tag3) (b := vNameV2NbWp) rfl rfl (by decide))
      (show vNameV2Tag3 ≠ vNameV2Qbe3Eval from VName.appendStr_ne_of_ne (by decide)),
      envK8, addMonoDefnEnv_constants_ne
        (show vNameV2Tag3 ≠ vNameV2Qbe3Sing from VName.appendStr_ne_of_ne (by decide)),
      envK7, addMonoDefnEnv_constants_self]
  have hOkTag3 : budV2Nb5Kissat8.okConst vNameV2Tag3 [] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
      Or.inr ⟨VName.appendStr_ne_of_ne (by decide),
        Or.inr ⟨VName.appendStr_ne_of_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩
  exact appDF_nd (appDF_nd (appDF_nd (appDF_nd (hasTypeB_const0 hTag3C hOkTag3) (hBt _)) (hBt _))
    (hBt _)) (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ Γ)

private theorem isDefEqB_v2_qbe3Sing_reduce {U : Nat} {v : Nat → Nat}
    (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray) :
    IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (vMkQbe3WpSingletonApp v2KissatQbe3Names v2KissatQbe3Codec mod fn b0 b1 b2)
      (VExpr.apps (.const vNameQbe3Sing [])
        [ vBoolCtor (isBvSolveMod mod), vBoolCtor (fn == "bv_solve_bytes_buf")
        , vBoolCtor (b0 == kissatUnsatBA), vBoolCtor (b1 == kissatFuelBA)
        , vBoolCtor (b2 == zeroByteArray 8192) ]) (.sort .zero) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  let b := VExpr.const vNameBool []
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' b
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  have hBt : ∀ c Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (vBoolCtor c) b := fun c _ => by
    cases c with
    | false => exact hasTypeB_const0 hC.2.2.2.2.1.1 hC.2.2.2.2.1.2
    | true => exact hasTypeB_const0 hC.2.2.2.2.2.1.1 hC.2.2.2.2.2.1.2
  have hT3 : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' vV2T3
      (.sort (.succ .zero)) := fun _ => hasTypeB_vV2T3 hExt.2.1 hExt.2.2
  have hSingC : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (.const vNameQbe3Sing []) vQbe3SingType := fun _ =>
    hasTypeB_const0 hC.2.2.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2.2.2
  have hSel : ∀ (i : Nat) (hi : i < 3) Γ',
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' (vV2Sel i)
        (.forallE b (.forallE b (.forallE b b))) := fun _ hi _ =>
    hasTypeB_vV2Sel hExt.2.1 hExt.2.2 hi
  have hDfS : envV2Nb5Kissat.defeqs ⟨0, .const vNameV2Qbe3Sing [], vV2Qbe3SingVal,
      vV2Qbe3SingType⟩ :=
    Or.inl (Or.inl (Or.inl (Or.inr rfl)))
  have hOkS : budV2Nb5Kissat8.okDefEq ⟨0, .const vNameV2Qbe3Sing [], vV2Qbe3SingVal,
      vV2Qbe3SingType⟩ [] := by
    have hne : ∀ c : VName, c ≠ vNameV2Qbe3Sing → ∀ r t,
        (⟨0, .const vNameV2Qbe3Sing [], vV2Qbe3SingVal, vV2Qbe3SingType⟩ : VDefEq) ≠
          ⟨0, .const c [], r, t⟩ := fun c hc _ _ heq => by
      have h1 := congrArg VDefEq.lhs heq; injection h1 with hnm _; exact hc hnm.symm
    exact Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
      Or.inr ⟨hne _ (vName_ne_of_root' rfl rfl (by decide)) _ _,
        Or.inr ⟨hne _ (VName.appendStr_ne_of_ne (by decide)) _ _, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
  have hIB : ∀ (c : Bool) e k, (vBoolCtor c).inst e k = vBoolCtor c :=
    fun c _ _ => by cases c <;> rfl
  have hLB : ∀ (c : Bool) n k, (vBoolCtor c).liftN n k = vBoolCtor c :=
    fun c _ _ => by cases c <;> rfl
  have hIT3 : ∀ e k, vV2T3.inst e k = vV2T3 := fun _ _ => by simp [vV2T3, VExpr.inst]
  have hISel0 : ∀ e k, (vV2Sel 0).inst e k = vV2Sel 0 := fun e k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k)
      (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2Sel 0) (by decide)).2) e
  have hISel1 : ∀ e k, (vV2Sel 1).inst e k = vV2Sel 1 := fun e k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k)
      (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2Sel 1) (by decide)).2) e
  have hISel2 : ∀ e k, (vV2Sel 2).inst e k = vV2Sel 2 := fun e k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k)
      (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2Sel 2) (by decide)).2) e
  have hIBy : ∀ a e k, (v2KissatQbe3Codec.vBytes a).inst e k = v2KissatQbe3Codec.vBytes a :=
    fun a e k =>
      vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) (v2KissatQbe3Codec.vBytes_wf a).2) e
  have hLBy : ∀ a n k, (v2KissatQbe3Codec.vBytes a).liftN n k = v2KissatQbe3Codec.vBytes a :=
    fun a n k =>
      vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) (v2KissatQbe3Codec.vBytes_wf a).2) n
  let cm := isBvSolveMod mod
  let cs := fn == "bv_solve_bytes_buf"
  let x0 := v2KissatQbe3Codec.vBytes b0
  let x1 := v2KissatQbe3Codec.vBytes b1
  let x2 := v2KissatQbe3Codec.vBytes b2
  have hPre : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (vMkQbe3WpSingletonApp v2KissatQbe3Names v2KissatQbe3Codec mod fn b0 b1 b2)
      (VExpr.apps vV2Qbe3SingVal [vBoolCtor cm, vBoolCtor cs, x0, x1, x2]) (.sort .zero) := by
    have hModE := isDefEqB_tag1_gen hExt.2.1 hExt.2.2 (U := U) (v := v) (Γ := [])
      envQbe3Witness_defeq_modTag budQbe3Witness8_okDefEq_modTag cm (vModPayloadProp mod)
      (hasTypeB_vModPayloadProp hExt.2.1 hExt.2.2 mod)
    have hSymE := isDefEqB_tag1_gen hExt.2.1 hExt.2.2 (U := U) (v := v) (Γ := [])
      envQbe3Witness_defeq_valTag budQbe3Witness8_okDefEq_valTag cs (vSymProp fn)
      (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
    have ha := appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd
      (isDefEqB_delta0 hDfS hOkS) hModE) hSymE) (hasTypeB_v2_vBytes b0)) (hasTypeB_v2_vBytes b1))
      (hasTypeB_v2_vBytes b2)
    simpa [vMkQbe3WpSingletonApp, v2KissatQbe3Names, vNameV2Qbe3Sing, v2KissatQbe3Codec,
      VExpr.apps, cm, cs, x0, x1, x2] using ha
  have hB1 := beta_nd (by simp [VLevel.eval]) (hB [])
    (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
        (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _)
          (.bvar (.succ (.succ (.succ (.succ .zero))))))
          (.bvar (.succ (.succ (.succ .zero)))))
          (appDF_nd (.bvar (.succ (.succ .zero))) (hSel 2 (by omega) _)))
          (appDF_nd (.bvar (.succ .zero)) (hSel 1 (by omega) _)))
          (appDF_nd (.bvar .zero) (hSel 0 (by omega) _))))))) (hBt cm [])
  have hB2 := IsDefEqB.trans (appDF_nd (by
      simpa [vV2Qbe3SingVal, VExpr.inst, hIB, hLB, hIT3, hISel0, hISel1, hISel2, VExpr.liftN,
        VExpr.liftN_zero, VExpr.apps, b] using hB1) (hBt cs []))
    (beta_nd (by simp [VLevel.eval]) (hB [])
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
        (.lamDF (by simp [VLevel.eval]) (hT3 _)
          (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _) (hBt cm _))
            (.bvar (.succ (.succ (.succ .zero)))))
            (appDF_nd (.bvar (.succ (.succ .zero))) (hSel 2 (by omega) _)))
            (appDF_nd (.bvar (.succ .zero)) (hSel 1 (by omega) _)))
            (appDF_nd (.bvar .zero) (hSel 0 (by omega) _)))))) (hBt cs []))
  have hB3 := IsDefEqB.trans (appDF_nd (by
      simpa [VExpr.inst, hIB, hLB, hIT3, hISel0, hISel1, hISel2, VExpr.liftN, VExpr.liftN_zero,
        VExpr.apps, b] using hB2) (hasTypeB_v2_vBytes b0))
    (beta_nd (by simp [VLevel.eval]) (hT3 [])
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
        (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _) (hBt cm _)) (hBt cs _))
          (appDF_nd (.bvar (.succ (.succ .zero))) (hSel 2 (by omega) _)))
          (appDF_nd (.bvar (.succ .zero)) (hSel 1 (by omega) _)))
          (appDF_nd (.bvar .zero) (hSel 0 (by omega) _))))) (hasTypeB_v2_vBytes b0))
  have hB4 := IsDefEqB.trans (appDF_nd (by
      simpa [VExpr.inst, hIB, hLB, hIT3, hISel0, hISel1, hISel2, VExpr.liftN, VExpr.liftN_zero,
        hIBy, hLBy, VExpr.apps, b] using hB3)
      (hasTypeB_v2_vBytes b1))
    (beta_nd (by simp [VLevel.eval]) (hT3 [])
      (.lamDF (by simp [VLevel.eval]) (hT3 _)
        (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _) (hBt cm _)) (hBt cs _))
          (appDF_nd (hasTypeB_v2_vBytes b0) (hSel 2 (by omega) _)))
          (appDF_nd (.bvar (.succ .zero)) (hSel 1 (by omega) _)))
          (appDF_nd (.bvar .zero) (hSel 0 (by omega) _)))) (hasTypeB_v2_vBytes b1))
  have hB5 := IsDefEqB.trans (appDF_nd (by
      simpa [VExpr.inst, hIB, hLB, hIT3, hISel0, hISel1, hISel2, VExpr.liftN, VExpr.liftN_zero,
        hIBy, hLBy, VExpr.apps, b] using hB4)
      (hasTypeB_v2_vBytes b2))
    (beta_nd (by simp [VLevel.eval]) (hT3 [])
      (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _) (hBt cm _)) (hBt cs _))
        (appDF_nd (hasTypeB_v2_vBytes b0) (hSel 2 (by omega) _)))
        (appDF_nd (hasTypeB_v2_vBytes b1) (hSel 1 (by omega) _)))
        (appDF_nd (.bvar .zero) (hSel 0 (by omega) _))) (hasTypeB_v2_vBytes b2))
  have hFlat : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (vMkQbe3WpSingletonApp v2KissatQbe3Names v2KissatQbe3Codec mod fn b0 b1 b2)
      (VExpr.apps (.const vNameQbe3Sing [])
        [vBoolCtor cm, vBoolCtor cs, .app x0 (vV2Sel 2), .app x1 (vV2Sel 1), .app x2 (vV2Sel 0)])
      (.sort .zero) :=
    .trans hPre (by
      simpa [vV2Qbe3SingVal, VExpr.inst, hIB, hLB, hIT3, hISel0, hISel1, hISel2, VExpr.liftN,
        VExpr.liftN_zero, hIBy, hLBy, VExpr.apps, b] using hB5)
  have hS0 := isDefEqB_v2_tag3_sel (U := U) (v := v) (Γ := [])
    (b0 == kissatUnsatBA) (b0 == kissatFuelBA) (b0 == zeroByteArray 8192) (vBytesProp b0) 2
    (by omega) (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
  have hS1 := isDefEqB_v2_tag3_sel (U := U) (v := v) (Γ := [])
    (b1 == kissatUnsatBA) (b1 == kissatFuelBA) (b1 == zeroByteArray 8192) (vBytesProp b1) 1
    (by omega) (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
  have hS2 := isDefEqB_v2_tag3_sel (U := U) (v := v) (Γ := [])
    (b2 == kissatUnsatBA) (b2 == kissatFuelBA) (b2 == zeroByteArray 8192) (vBytesProp b2) 0
    (by omega) (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
  exact .trans hFlat (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC []) (hBt cm []))
    (hBt cs [])) hS0) hS1) hS2)

private theorem isDefEqB_v2_nbWp_reduce {U : Nat} {v : Nat → Nat}
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) :
    IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (vV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec symBs b0 b1 workCap)
      (VExpr.apps (.const vNameQbe3Sing [])
        [ vBoolCtor (b0 == kissatUnsatBA), vBoolCtor (b1 == kissatFuelBA)
        , vBoolCtor (workCap == 8192), .const vNameBoolTrue [], .const vNameBoolTrue [] ])
      (.sort .zero) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  let b := VExpr.const vNameBool []
  let bt := VExpr.const vNameBoolTrue []
  have hN : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (.const vNameNat []) (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.1.1 hC.1.2
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' b
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  have hBt : ∀ c Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (vBoolCtor c) b := fun c _ => by
    cases c with
    | false => exact hasTypeB_const0 hC.2.2.2.2.1.1 hC.2.2.2.2.1.2
    | true => exact hasTypeB_const0 hC.2.2.2.2.2.1.1 hC.2.2.2.2.2.1.2
  have hT3 : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' vV2T3
      (.sort (.succ .zero)) := fun _ => hasTypeB_vV2T3 hExt.2.1 hExt.2.2
  have hSingC : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (.const vNameQbe3Sing []) vQbe3SingType := fun _ =>
    hasTypeB_const0 hC.2.2.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2.2.2
  have hSel : ∀ (i : Nat) (hi : i < 3) Γ',
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' (vV2Sel i)
        (.forallE b (.forallE b (.forallE b b))) := fun _ hi _ =>
    hasTypeB_vV2Sel hExt.2.1 hExt.2.2 hi
  have hDfW : envV2Nb5Kissat.defeqs ⟨0, .const vNameV2NbWp [], vV2NbWpVal, vV2NbWpType⟩ :=
    Or.inl (Or.inr rfl)
  have hOkW : budV2Nb5Kissat8.okDefEq ⟨0, .const vNameV2NbWp [], vV2NbWpVal, vV2NbWpType⟩ [] :=
    Or.inr ⟨fun heq => by
        have h1 := congrArg VDefEq.lhs heq; injection h1 with hnm _
        exact vName_ne_of_root' rfl rfl (by decide) hnm, Or.inl ⟨rfl, rfl⟩⟩
  have hIB : ∀ (c : Bool) e k, (vBoolCtor c).inst e k = vBoolCtor c :=
    fun c _ _ => by cases c <;> rfl
  have hLB : ∀ (c : Bool) n k, (vBoolCtor c).liftN n k = vBoolCtor c :=
    fun c _ _ => by cases c <;> rfl
  have hIT3 : ∀ e k, vV2T3.inst e k = vV2T3 := fun _ _ => by simp [vV2T3, VExpr.inst]
  have hISel0 : ∀ e k, (vV2Sel 0).inst e k = vV2Sel 0 := fun e k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k)
      (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2Sel 0) (by decide)).2) e
  have hISel1 : ∀ e k, (vV2Sel 1).inst e k = vV2Sel 1 := fun e k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k)
      (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2Sel 1) (by decide)).2) e
  have hISel2 : ∀ e k, (vV2Sel 2).inst e k = vV2Sel 2 := fun e k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k)
      (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2Sel 2) (by decide)).2) e
  have hIBy : ∀ a e k, (v2KissatQbe3Codec.vBytes a).inst e k = v2KissatQbe3Codec.vBytes a :=
    fun a e k =>
      vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) (v2KissatQbe3Codec.vBytes_wf a).2) e
  have hLBy : ∀ a n k, (v2KissatQbe3Codec.vBytes a).liftN n k = v2KissatQbe3Codec.vBytes a :=
    fun a n k =>
      vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) (v2KissatQbe3Codec.vBytes_wf a).2) n
  let x0 := v2KissatQbe3Codec.vBytes b0
  let x1 := v2KissatQbe3Codec.vBytes b1
  let cw := workCap == 8192
  have hPre : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (vV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec symBs b0 b1 workCap)
      (VExpr.apps vV2NbWpVal [trStrLit symBs, x0, x1, vBoolCtor cw]) (.sort .zero) := by
    have hWE := isDefEqB_tag1_gen hExt.2.1 hExt.2.2 (U := U) (v := v) (Γ := [])
      envQbe3Witness_defeq_valTag budQbe3Witness8_okDefEq_valTag cw (vNatProp workCap)
      (v2_vNatProp_ty hExt.2.1 hExt.2.2 workCap [])
    have ha := appDF_nd (appDF_nd (appDF_nd (appDF_nd
      (isDefEqB_delta0 hDfW hOkW) (hasTypeB_v2_trStrLit symBs))
      (isDefEqB_v2_baMk (hasTypeB_v2_vBytes b0))) (isDefEqB_v2_baMk (hasTypeB_v2_vBytes b1))) hWE
    simpa [vV2Nb5ExpectedType, v2KissatNbCodec, VExpr.apps, lkV2NbWpName, vNameV2NbWp,
      x0, x1, cw] using ha
  have hB1 : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (.app vV2NbWpVal (trStrLit symBs))
      (.lam vV2T3 (.lam vV2T3 (.lam b (VExpr.apps (.const vNameQbe3Sing [])
        [.app (.bvar 2) (vV2Sel 2), .app (.bvar 1) (vV2Sel 1), .bvar 0, bt, bt]))))
      (.forallE vV2T3 (.forallE vV2T3 (.forallE b (.sort .zero)))) := by
    have hb := beta_nd (by simp [VLevel.eval]) (hN [])
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
        (.lamDF (by simp [VLevel.eval]) (hB _) (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd
          (hSingC _)
          (appDF_nd (.bvar (.succ (.succ .zero))) (hSel 2 (by omega) _)))
          (appDF_nd (.bvar (.succ .zero)) (hSel 1 (by omega) _))) (.bvar .zero))
          (hBt true _)) (hBt true _))))) (hasTypeB_v2_trStrLit symBs)
    simpa [vV2NbWpVal, vBoolCtor, VExpr.inst, hIT3, hISel0, hISel1, hISel2, VExpr.liftN,
      VExpr.liftN_zero, VExpr.apps, b, bt] using hb
  have hB2 : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (.app (.app vV2NbWpVal (trStrLit symBs)) x0)
      (.lam vV2T3 (.lam b (VExpr.apps (.const vNameQbe3Sing [])
        [.app x0 (vV2Sel 2), .app (.bvar 1) (vV2Sel 1), .bvar 0, bt, bt])))
      (.forallE vV2T3 (.forallE b (.sort .zero))) := by
    have hb := IsDefEqB.trans (appDF_nd hB1 (hasTypeB_v2_vBytes b0))
      (beta_nd (by simp [VLevel.eval]) (hT3 [])
        (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hB _)
          (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _)
            (appDF_nd (.bvar (.succ (.succ .zero))) (hSel 2 (by omega) _)))
            (appDF_nd (.bvar (.succ .zero)) (hSel 1 (by omega) _))) (.bvar .zero))
            (hBt true _)) (hBt true _)))) (hasTypeB_v2_vBytes b0))
    simpa [VExpr.inst, hIT3, hISel0, hISel1, hISel2, VExpr.liftN, VExpr.liftN_zero, hIBy, hLBy,
      VExpr.apps, b, bt, x0] using hb
  have hB3 : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (.app (.app (.app vV2NbWpVal (trStrLit symBs)) x0) x1)
      (.lam b (VExpr.apps (.const vNameQbe3Sing [])
        [.app x0 (vV2Sel 2), .app x1 (vV2Sel 1), .bvar 0, bt, bt]))
      (.forallE b (.sort .zero)) := by
    have hb := IsDefEqB.trans (appDF_nd hB2 (hasTypeB_v2_vBytes b1))
      (beta_nd (by simp [VLevel.eval]) (hT3 [])
        (.lamDF (by simp [VLevel.eval]) (hB _)
          (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _)
            (appDF_nd (hasTypeB_v2_vBytes b0) (hSel 2 (by omega) _)))
            (appDF_nd (.bvar (.succ .zero)) (hSel 1 (by omega) _))) (.bvar .zero))
            (hBt true _)) (hBt true _))) (hasTypeB_v2_vBytes b1))
    simpa [VExpr.inst, hIT3, hISel0, hISel1, hISel2, VExpr.liftN, VExpr.liftN_zero, hIBy, hLBy,
      VExpr.apps, b, bt, x0, x1] using hb
  have hB4 : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (VExpr.apps vV2NbWpVal [trStrLit symBs, x0, x1, vBoolCtor cw])
      (VExpr.apps (.const vNameQbe3Sing [])
        [.app x0 (vV2Sel 2), .app x1 (vV2Sel 1), vBoolCtor cw, bt, bt]) (.sort .zero) := by
    have hb := IsDefEqB.trans (appDF_nd hB3 (hBt cw []))
      (beta_nd (by simp [VLevel.eval]) (hB [])
        (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC _)
          (appDF_nd (hasTypeB_v2_vBytes b0) (hSel 2 (by omega) _)))
          (appDF_nd (hasTypeB_v2_vBytes b1) (hSel 1 (by omega) _))) (.bvar .zero))
          (hBt true _)) (hBt true _)) (hBt cw []))
    simpa [VExpr.inst, hIB, hLB, hIT3, hISel0, hISel1, hISel2, VExpr.liftN, VExpr.liftN_zero,
      hIBy, hLBy, VExpr.apps, b, bt, x0, x1] using hb
  have hFlat : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (vV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec symBs b0 b1 workCap)
      (VExpr.apps (.const vNameQbe3Sing [])
        [.app x0 (vV2Sel 2), .app x1 (vV2Sel 1), vBoolCtor cw, bt, bt]) (.sort .zero) :=
    .trans hPre hB4
  have hS0 := isDefEqB_v2_tag3_sel (U := U) (v := v) (Γ := [])
    (b0 == kissatUnsatBA) (b0 == kissatFuelBA) (b0 == zeroByteArray 8192) (vBytesProp b0) 2
    (by omega) (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
  have hS1 := isDefEqB_v2_tag3_sel (U := U) (v := v) (Γ := [])
    (b1 == kissatUnsatBA) (b1 == kissatFuelBA) (b1 == zeroByteArray 8192) (vBytesProp b1) 1
    (by omega) (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
  exact .trans hFlat (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hSingC []) hS0) hS1)
    (hBt cw [])) (hBt true [])) (hBt true []))

private theorem hasTypeB_v2_qbe3Sing_true5 :
    HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat 0 (fun _ => 0) []
      (.const vNameTrueIntro [])
      (VExpr.apps (.const vNameQbe3Sing [])
        [.const vNameBoolTrue [], .const vNameBoolTrue [], .const vNameBoolTrue [],
         .const vNameBoolTrue [], .const vNameBoolTrue []]) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  obtain ⟨_, h', ty', htrH, htrTy, htyB, _⟩ := nv_qbe3Ret42_proofGate_accept.2.1
  have hEqH : h' = .const vNameTrueIntro [] := by cases htrH with | const hu => cases hu; rfl
  have hEqTy := trExprS_qbe3WpSingletonType_inv htrTy
  subst hEqH; subst hEqTy
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  have hD0 := isDefEqB_tag1_gen hExt.2.1 hExt.2.2 (U := 0) (v := fun _ => 0) (Γ := [])
    envQbe3Witness_defeq_modTag budQbe3Witness8_okDefEq_modTag true
    (vModPayloadProp qbe3Ret42Mod) (hasTypeB_vModPayloadProp hExt.2.1 hExt.2.2 qbe3Ret42Mod)
  have hD1 := isDefEqB_tag1_gen hExt.2.1 hExt.2.2 (U := 0) (v := fun _ => 0) (Γ := [])
    envQbe3Witness_defeq_valTag budQbe3Witness8_okDefEq_valTag true
    (vSymProp "qbe3_ret42") (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
  have hD2 := isDefEqB_tag1_gen hExt.2.1 hExt.2.2 (U := 0) (v := fun _ => 0) (Γ := [])
    envQbe3Witness_defeq_valTag budQbe3Witness8_okDefEq_valTag true
    (vBytesProp ByteArray.empty) (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
  have hConv : IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat 0 (fun _ => 0) []
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty)
      (VExpr.apps (.const vNameQbe3Sing [])
        [.const vNameBoolTrue [], .const vNameBoolTrue [], .const vNameBoolTrue [],
         .const vNameBoolTrue [], .const vNameBoolTrue []]) (.sort .zero) := by
    have ha := appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd
      (hasTypeB_const0 hC.2.2.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2.2.2) hD0) hD1) hD2) hD2) hD2
    simpa [vMkQbe3WpSingletonApp, qbe3ConcreteSyntaxCodec, vNameQbe3Sing, vNameQbe3ModTag,
      vNameQbe3ValTag, VExpr.apps, isRet42Mod_self, vBoolCtor] using ha
  exact .defeq (by simp [VLevel.eval]) hConv (htyB.mono_env hExt.2.2 hExt.2.1)

private theorem isDefEqB_v2_qbe3Eval_beta {U : Nat} {v : Nat → Nat}
    {eM eS e0 e1 e2 h' : VExpr}
    (hMCl : eM.ClosedN 0) (hSCl : eS.ClosedN 0)
    (h0Cl : e0.ClosedN 0) (h1Cl : e1.ClosedN 0) (h2Cl : e2.ClosedN 0)
    (hModTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      eM (.const vNameBool []))
    (hSymTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      eS (.const vNameBool []))
    (h0Ty : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v [] e0 vV2T3)
    (h1Ty : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v [] e1 vV2T3)
    (h2Ty : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v [] e2 vV2T3)
    (hTyU : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v [] h'
      (VExpr.apps (.const vNameV2Qbe3Sing []) [eM, eS, e0, e1, e2])) :
    IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (VExpr.apps (.const vNameV2Qbe3Eval []) [eM, eS, e0, e1, e2, h'])
      (vOutProp qbe3OutKissat20) (.sort .zero) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  let b := VExpr.const vNameBool []
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' b
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  have hT3 : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' vV2T3
      (.sort (.succ .zero)) := fun _ => hasTypeB_vV2T3 hExt.2.1 hExt.2.2
  have hSing2C : envV2Nb5Kissat.constants vNameV2Qbe3Sing = some ⟨0, vV2Qbe3SingType⟩ := by
    rw [v2_env_const_skip3
      (vName_ne_of_root' (a := vNameV2Qbe3Sing) (b := vNameV2EvalNb) rfl rfl (by decide))
      (vName_ne_of_root' (a := vNameV2Qbe3Sing) (b := vNameV2NbWp) rfl rfl (by decide))
      (show vNameV2Qbe3Sing ≠ vNameV2Qbe3Eval from VName.appendStr_ne_of_ne (by decide)),
      envK8, addMonoDefnEnv_constants_self]
  have hOkSing2 : budV2Nb5Kissat8.okConst vNameV2Qbe3Sing [] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
      Or.inr ⟨VName.appendStr_ne_of_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩
  have hDfE : envV2Nb5Kissat.defeqs ⟨0, .const vNameV2Qbe3Eval [], vV2Qbe3EvalVal,
      vV2Qbe3EvalType⟩ := Or.inl (Or.inl (Or.inr rfl))
  have hOkE : budV2Nb5Kissat8.okDefEq ⟨0, .const vNameV2Qbe3Eval [], vV2Qbe3EvalVal,
      vV2Qbe3EvalType⟩ [] :=
    Or.inr ⟨fun heq => vName_ne_of_root' (a := vNameV2Qbe3Eval) (b := vNameV2EvalNb) rfl rfl
        (by decide) (by have h1 := congrArg VDefEq.lhs heq; injection h1),
      Or.inr ⟨fun heq => vName_ne_of_root' (a := vNameV2Qbe3Eval) (b := vNameV2NbWp) rfl rfl
          (by decide) (by have h1 := congrArg VDefEq.lhs heq; injection h1), Or.inl ⟨rfl, rfl⟩⟩⟩
  have hOutCl := (qbe3ConcreteSyntaxCodec.vOut_wf qbe3OutKissat20).2
  have hOutI : ∀ a k, (vOutProp qbe3OutKissat20).inst a k = vOutProp qbe3OutKissat20 :=
    fun a k => vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) hOutCl) a
  have hIT3 : ∀ a k, vV2T3.inst a k = vV2T3 := fun _ _ => by simp [vV2T3, VExpr.inst]
  have hT3Cl : vV2T3.ClosedN 0 := (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2T3) (by decide)).2
  have hSingApp : ∀ {Γ'} {a0 a1 a2 a3 a4 : VExpr},
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a0 b →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a1 b →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a2 vV2T3 →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a3 vV2T3 →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a4 vV2T3 →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
        (VExpr.apps (.const vNameV2Qbe3Sing []) [a0, a1, a2, a3, a4]) (.sort .zero) :=
    fun ha0 ha1 ha2 ha3 ha4 =>
      appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hasTypeB_const0 hSing2C hOkSing2) ha0) ha1)
        ha2) ha3) ha4
  have hcl := nv_envV2Nb5Kissat_wfStd3B8.closed
  have hMT' : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' eM b :=
    fun Γ' => by
      have hw := Spec.CallSafeAdequacy.IsDefEqB.weakenN (Δ := Γ') hcl hModTy
      simpa [HasTypeB, List.append_nil, vExpr_liftN_closedN hMCl Γ'.length, VExpr.liftN, b] using hw
  have hST' : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' eS b :=
    fun Γ' => by
      have hw := Spec.CallSafeAdequacy.IsDefEqB.weakenN (Δ := Γ') hcl hSymTy
      simpa [HasTypeB, List.append_nil, vExpr_liftN_closedN hSCl Γ'.length, VExpr.liftN, b] using hw
  have h0T' : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' e0 vV2T3 :=
    fun Γ' => by
      have hw := Spec.CallSafeAdequacy.IsDefEqB.weakenN (Δ := Γ') hcl h0Ty
      simpa [HasTypeB, List.append_nil, vExpr_liftN_closedN h0Cl Γ'.length,
        vExpr_liftN_closedN hT3Cl Γ'.length] using hw
  have h1T' : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' e1 vV2T3 :=
    fun Γ' => by
      have hw := Spec.CallSafeAdequacy.IsDefEqB.weakenN (Δ := Γ') hcl h1Ty
      simpa [HasTypeB, List.append_nil, vExpr_liftN_closedN h1Cl Γ'.length,
        vExpr_liftN_closedN hT3Cl Γ'.length] using hw
  have hEvalValLwf : vV2Qbe3EvalVal.LevelWF 0 := by
    have hOut := (qbe3ConcreteSyntaxCodec.vOut_wf qbe3OutKissat20).1
    have hT3w := (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2T3) (by decide)).1
    have hHead := (VExpr.wf_of_wfBool (U := 0) (n := 5) (e := vV2Qbe3SingHeadApp) (by decide)).1
    have hBw : (VExpr.const vNameBool []).LevelWF 0 := fun _ h => nomatch h
    exact ⟨hBw, hBw, hT3w, hT3w, hT3w, hHead, hOut⟩
  have hOutTy : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (vOutProp qbe3OutKissat20) (.sort .zero) := fun Γ' =>
    hasTypeB_vOutProp hExt.2.1 hExt.2.2 qbe3OutKissat20 Γ'
  have hE0 := isDefEqB_delta0 (U := U) (v := v) (Γ := []) hDfE hOkE hEvalValLwf
  unfold vV2Qbe3EvalVal at hE0
  generalize vOutProp qbe3OutKissat20 = outP at hE0 hOutI hOutTy ⊢
  have hE1 := IsDefEqB.trans (.appDF hE0 hModTy)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
        (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval])
          (hSingApp (.bvar (.succ (.succ (.succ (.succ .zero)))))
            (.bvar (.succ (.succ (.succ .zero))))
            (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
          (hOutTy _)))))) hModTy)
  have hMI : ∀ a k, eM.inst a k = eM := fun a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) hMCl) a
  have hSI : ∀ a k, eS.inst a k = eS := fun a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) hSCl) a
  have h0I : ∀ a k, e0.inst a k = e0 := fun a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) h0Cl) a
  have h1I : ∀ a k, e1.inst a k = e1 := fun a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) h1Cl) a
  have hML : ∀ n k, eM.liftN n k = eM := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) hMCl) n
  have hSL : ∀ n k, eS.liftN n k = eS := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) hSCl) n
  have h0L : ∀ n k, e0.liftN n k = e0 := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) h0Cl) n
  have h1L : ∀ n k, e1.liftN n k = e1 := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) h1Cl) n
  have h2L : ∀ n k, e2.liftN n k = e2 := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) h2Cl) n
  have hE2 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hOutI, VExpr.apps, vV2Qbe3SingHeadApp, hML, b] using hE1) hSymTy)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
        (.lamDF (by simp [VLevel.eval]) (hSingApp (hMT' _) (.bvar (.succ (.succ (.succ .zero))))
          (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
          (hOutTy _))))) hSymTy)
  have hE3 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hOutI, VExpr.apps, hMI, hSL, b] using hE2) h0Ty)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval])
        (hSingApp (hMT' _) (hST' _) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
          (.bvar .zero)) (hOutTy _)))) h0Ty)
  have hE4 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hOutI, VExpr.apps, hMI, hSI, h0L, b] using hE3) h1Ty)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
      (.lamDF (by simp [VLevel.eval]) (hSingApp (hMT' _) (hST' _)
        (h0T' _) (.bvar (.succ .zero)) (.bvar .zero)) (hOutTy _))) h1Ty)
  have hE5 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hOutI, VExpr.apps, hMI, hSI, h0I, h1L, b] using hE4) h2Ty)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval])
      (hSingApp (hMT' _) (hST' _) (h0T' _) (h1T' _) (.bvar .zero)) (hOutTy _)) h2Ty)
  have hE6 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hOutI, VExpr.apps, hMI, hSI, h0I, h1I, h2L, b] using hE5) hTyU)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hSingApp hModTy hSymTy h0Ty h1Ty h2Ty)
      (hOutTy _) hTyU)
  simpa [VExpr.apps, hOutI, VExpr.inst] using hE6

private theorem isDefEqB_v2_evalNb_beta {U : Nat} {v : Nat → Nat}
    {eS e0 e1 eW h' : VExpr}
    (hSCl : eS.ClosedN 0) (h0Cl : e0.ClosedN 0) (h1Cl : e1.ClosedN 0) (hWCl : eW.ClosedN 0)
    (hSTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      eS (.const vNameNat []))
    (h0Ty : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v [] e0 vV2T3)
    (h1Ty : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v [] e1 vV2T3)
    (hWTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      eW (.const vNameBool []))
    (hTyU : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v [] h'
      (VExpr.apps (.const vNameV2NbWp []) [eS, e0, e1, eW])) :
    IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
      (VExpr.apps (.const vNameV2EvalNb []) [eS, e0, e1, eW, h'])
      (trNatLit 20) (.const vNameNat []) := by
  have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
  have hC := qbe3Base_consts hExt.2.1 hExt.2.2
  let b := VExpr.const vNameBool []
  have hN : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (.const vNameNat []) (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.1.1 hC.1.2
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' b
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  have hT3 : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' vV2T3
      (.sort (.succ .zero)) := fun _ => hasTypeB_vV2T3 hExt.2.1 hExt.2.2
  have hNatLit : ∀ n Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (trNatLit n) (.const vNameNat []) := fun n Γ' => by
    induction n with
    | zero => exact hasTypeB_const0 hC.2.1.1 hC.2.1.2
    | succ _ ih => exact .appDF (hasTypeB_const0 hC.2.2.1.1 hC.2.2.1.2) ih
  have hNbWpC : envV2Nb5Kissat.constants vNameV2NbWp = some ⟨0, vV2NbWpType⟩ := by
    rw [envV2Nb5Kissat, addMonoDefnEnv_constants_ne
      (vName_ne_of_root' (a := vNameV2NbWp) (b := vNameV2EvalNb) rfl rfl (by decide)),
      envK10, addMonoDefnEnv_constants_self]
  have hOkNbWp : budV2Nb5Kissat8.okConst vNameV2NbWp [] :=
    Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hDfEv : envV2Nb5Kissat.defeqs ⟨0, .const vNameV2EvalNb [], vV2EvalNbVal,
      vV2EvalNbType⟩ := Or.inr rfl
  have hNbApp : ∀ {Γ'} {a0 a1 a2 a3 : VExpr},
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a0 (.const vNameNat []) →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a1 vV2T3 →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a2 vV2T3 →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' a3 b →
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
        (VExpr.apps (.const vNameV2NbWp []) [a0, a1, a2, a3]) (.sort .zero) :=
    fun ha0 ha1 ha2 ha3 =>
      appDF_nd (appDF_nd (appDF_nd (appDF_nd (hasTypeB_const0 hNbWpC hOkNbWp) ha0) ha1) ha2) ha3
  have hcl := nv_envV2Nb5Kissat_wfStd3B8.closed
  have hT3Cl : vV2T3.ClosedN 0 := (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2T3) (by decide)).2
  have hST' : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      eS (.const vNameNat []) := fun Γ' => by
    have hw := Spec.CallSafeAdequacy.IsDefEqB.weakenN (Δ := Γ') hcl hSTy
    simpa [HasTypeB, List.append_nil, vExpr_liftN_closedN hSCl Γ'.length, VExpr.liftN] using hw
  have h0T' : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' e0 vV2T3 :=
    fun Γ' => by
      have hw := Spec.CallSafeAdequacy.IsDefEqB.weakenN (Δ := Γ') hcl h0Ty
      simpa [HasTypeB, List.append_nil, vExpr_liftN_closedN h0Cl Γ'.length,
        vExpr_liftN_closedN hT3Cl Γ'.length] using hw
  have h1T' : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ' e1 vV2T3 :=
    fun Γ' => by
      have hw := Spec.CallSafeAdequacy.IsDefEqB.weakenN (Δ := Γ') hcl h1Ty
      simpa [HasTypeB, List.append_nil, vExpr_liftN_closedN h1Cl Γ'.length,
        vExpr_liftN_closedN hT3Cl Γ'.length] using hw
  have hIT3 : ∀ a k, vV2T3.inst a k = vV2T3 := fun _ _ => by simp [vV2T3, VExpr.inst]
  have hI20 : ∀ a k, (trNatLit 20).inst a k = trNatLit 20 :=
    fun a k => vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) (trNatLit_wf 0 0 20).2) a
  have hSI : ∀ a k, eS.inst a k = eS := fun a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) hSCl) a
  have h0I : ∀ a k, e0.inst a k = e0 := fun a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) h0Cl) a
  have h1I : ∀ a k, e1.inst a k = e1 := fun a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) h1Cl) a
  have hSL : ∀ n k, eS.liftN n k = eS := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) hSCl) n
  have h0L : ∀ n k, e0.liftN n k = e0 := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) h0Cl) n
  have h1L : ∀ n k, e1.liftN n k = e1 := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) h1Cl) n
  have hWL : ∀ n k, eW.liftN n k = eW := fun n k =>
    vExpr_liftN_closedN (VExpr.closedN_mono (Nat.zero_le k) hWCl) n
  have hEvValLwf : vV2EvalNbVal.LevelWF 0 := by
    have hNw : (VExpr.const vNameNat []).LevelWF 0 := fun _ h => nomatch h
    have hBw : (VExpr.const vNameBool []).LevelWF 0 := fun _ h => nomatch h
    have hT3w := (VExpr.wf_of_wfBool (U := 0) (n := 0) (e := vV2T3) (by decide)).1
    have hHw := (VExpr.wf_of_wfBool (U := 0) (n := 4) (e := vV2NbWpHeadApp) (by decide)).1
    exact ⟨hNw, hT3w, hT3w, hBw, hHw, (trNatLit_wf 0 5 20).1⟩
  have h20Ty : ∀ Γ', HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v Γ'
      (trNatLit 20) (.const vNameNat []) := fun Γ' => hNatLit 20 Γ'
  have hOkEv : budV2Nb5Kissat8.okDefEq ⟨0, .const vNameV2EvalNb [], vV2EvalNbVal,
      vV2EvalNbType⟩ [] := Or.inl ⟨rfl, rfl⟩
  have hE0 := isDefEqB_delta0 (U := U) (v := v) (Γ := []) hDfEv hOkEv hEvValLwf
  unfold vV2EvalNbVal at hE0
  generalize trNatLit 20 = out20 at hE0 hI20 h20Ty ⊢
  have hE1 := IsDefEqB.trans (.appDF hE0 hSTy)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hN _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
      (.lamDF (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.lamDF (by simp [VLevel.eval]) (hNbApp (.bvar (.succ (.succ (.succ .zero))))
          (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero)) (h20Ty _))))) hSTy)
  have hE2 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hI20, VExpr.apps, vV2NbWpHeadApp, hSL, b] using hE1) h0Ty)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hT3 _)
      (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval])
        (hNbApp (hST' _) (.bvar (.succ (.succ .zero)))
          (.bvar (.succ .zero)) (.bvar .zero)) (h20Ty _)))) h0Ty)
  have hE3 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hI20, VExpr.apps, hSI, h0L, b] using hE2) h1Ty)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hT3 _) (.lamDF (by simp [VLevel.eval]) (hB _)
      (.lamDF (by simp [VLevel.eval]) (hNbApp (hST' _) (h0T' _) (.bvar (.succ .zero)) (.bvar .zero))
        (h20Ty _))) h1Ty)
  have hE4 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hI20, VExpr.apps, hSI, h0I, h1L, b] using hE3) hWTy)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval])
      (hNbApp (hST' _) (h0T' _) (h1T' _) (.bvar .zero)) (h20Ty _)) hWTy)
  have hE5 := IsDefEqB.trans (.appDF (by
      simpa [VExpr.inst, hIT3, hI20, VExpr.apps, hSI, h0I, h1I, hWL, b] using hE4) hTyU)
    (IsDefEqB.beta (by simp [VLevel.eval]) (hNbApp hSTy h0Ty h1Ty hWTy) (h20Ty _) hTyU)
  simpa [VExpr.apps, hI20, VExpr.inst] using hE5

private theorem lkStrName_ne_str {p1 p2 : LkName} {s1 s2 : String} (hne : s1 ≠ s2) :
    LkName.str p1 s1.toUTF8.toList ≠ LkName.str p2 s2.toUTF8.toList := fun h => by
  injection h with _ hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem lkName_beq_false {a b : LkName} (h : a ≠ b) : (a == b) = false := by
  cases hc : (a == b) with
  | false => rfl
  | true => exact absurd (beq_iff_eq.mp hc) h

private theorem vLevel_eval_eq_of_wf0 : ∀ {l : VLevel}, l.WF 0 → ∀ (v1 v2 : Nat → Nat),
    l.eval v1 = l.eval v2
  | .zero, _, _, _ => rfl
  | .succ l, h, v1, v2 => congrArg (· + 1) (vLevel_eval_eq_of_wf0 (l := l) h v1 v2)
  | .max a b, ⟨ha, hb⟩, v1, v2 => by
      simp [VLevel.eval, vLevel_eval_eq_of_wf0 ha v1 v2, vLevel_eval_eq_of_wf0 hb v1 v2]
  | .imax a b, ⟨ha, hb⟩, v1, v2 => by
      simp [VLevel.eval, vLevel_eval_eq_of_wf0 ha v1 v2, vLevel_eval_eq_of_wf0 hb v1 v2]
  | .param _, h, _, _ => absurd h (Nat.not_lt_zero _)

private theorem isDefEqB_of_U0 {bud : VBudget} {env : Spec.VEnv} (_hcl : env.Closed)
    {v0 : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB (fun k => k ≤ 8) bud env 0 v0 Γ e1 e2 A)
    (hΓ : ∀ T ∈ Γ, T.LevelWF 0) (U : Nat) (v : Nat → Nat) :
    e1.LevelWF 0 ∧ e2.LevelWF 0 ∧ A.LevelWF 0 ∧
    IsDefEqB (fun k => k ≤ 8) bud env U v Γ e1 e2 A := by
  induction h with
  | bvar hl =>
    have hA : ∀ {Γ' i T}, VLookup Γ' i T → (∀ X ∈ Γ', X.LevelWF 0) → T.LevelWF 0 := by
      intro Γ' i T hlk; induction hlk with
      | zero => intro hG; exact VExpr.levelWF_liftN (hG _ List.mem_cons_self)
      | succ _ ih =>
        intro hG; exact VExpr.levelWF_liftN (ih fun X hX => hG X (List.mem_cons_of_mem _ hX))
    exact ⟨trivial, trivial, hA hl hΓ, .bvar hl⟩
  | symm _ ih =>
    obtain ⟨h1, h2, hA, hd⟩ := ih hΓ; exact ⟨h2, h1, hA, .symm hd⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨h1, _, hA, hd1⟩ := ih1 hΓ; obtain ⟨_, h3, _, hd2⟩ := ih2 hΓ
    exact ⟨h1, h3, hA, .trans hd1 hd2⟩
  | sortDF h1 h2 heq hIn =>
    have hev := vLevel_eval_eq_of_wf0 h1 v v0
    exact ⟨h1, h2, h1, .sortDF (VLevel.wf_mono (Nat.zero_le U) h1)
      (VLevel.wf_mono (Nat.zero_le U) h2) heq (by rw [hev]; exact hIn)⟩
  | constDF hc hl1 hl2 hw1 hw2 heq hok =>
    have hmap : List.map (VLevel.eval v) _ = List.map (VLevel.eval v0) _ :=
      List.map_congr_left fun l hl => vLevel_eval_eq_of_wf0 (hw1 l hl) v v0
    exact ⟨hw1, hw2, VExpr.levelWF_instL _ hw1,
      .constDF hc hl1 hl2 (fun l hl => VLevel.wf_mono (Nat.zero_le U) (hw1 l hl))
        (fun l hl => VLevel.wf_mono (Nat.zero_le U) (hw2 l hl)) heq (by rw [hmap]; exact hok)⟩
  | appDF _ _ ihf iha =>
    obtain ⟨hf1, hf2, hAB, hdf⟩ := ihf hΓ; obtain ⟨ha1, ha2, _, hda⟩ := iha hΓ
    exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, VExpr.levelWF_inst hAB.2 ha1, .appDF hdf hda⟩
  | @lamDF Γ' A1 _ _ _ _ _ hIn _ _ ihA ihb =>
    obtain ⟨hA1, hA2, hu, hdA⟩ := ihA hΓ
    obtain ⟨hb1, hb2, hB, hdb⟩ := ihb fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA1; exact hΓ T hT'
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨⟨hA1, hb1⟩, ⟨hA2, hb2⟩, ⟨hA1, hB⟩, .lamDF (by rw [hev]; exact hIn) hdA hdb⟩
  | @forallEDF Γ' A1 _ _ _ _ _ hInu hInw _ _ ihA ihB =>
    obtain ⟨hA1, hA2, hu, hdA⟩ := ihA hΓ
    obtain ⟨hB1, hB2, hw, hdB⟩ := ihB fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA1; exact hΓ T hT'
    have hevu := vLevel_eval_eq_of_wf0 hu v v0
    have hevw := vLevel_eval_eq_of_wf0 hw v v0
    exact ⟨⟨hA1, hB1⟩, ⟨hA2, hB2⟩, ⟨hu, hw⟩,
      .forallEDF (by rw [hevu]; exact hInu) (by rw [hevw]; exact hInw) hdA hdB⟩
  | defeq hIn _ _ ihAB ihe =>
    obtain ⟨_, hB, hu, hdAB⟩ := ihAB hΓ; obtain ⟨h1, h2, _, hde⟩ := ihe hΓ
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨h1, h2, hB, .defeq (by rw [hev]; exact hIn) hdAB hde⟩
  | @beta Γ' A' _ _ _ _ hIn _ _ _ ihA ihb iha =>
    obtain ⟨hA, _, hu, hdA⟩ := ihA hΓ
    obtain ⟨hb, _, hB, hdb⟩ := ihb fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA; exact hΓ T hT'
    obtain ⟨ha, _, _, hda⟩ := iha hΓ
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨⟨⟨hA, hb⟩, ha⟩, VExpr.levelWF_inst hb ha, VExpr.levelWF_inst hB ha,
      .beta (by rw [hev]; exact hIn) hdA hdb hda⟩
  | eta hIn _ _ ihf ihA =>
    obtain ⟨hf, _, hAB, hdf⟩ := ihf hΓ; obtain ⟨hA, _, hu, hdA⟩ := ihA hΓ
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨⟨hA, ⟨VExpr.levelWF_liftN hf, trivial⟩⟩, hf, hAB,
      .eta (by rw [hev]; exact hIn) hdf hdA⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    obtain ⟨hp, _, _, hdp⟩ := ihp hΓ; obtain ⟨h1, _, _, hd1⟩ := ih1 hΓ
    obtain ⟨h2, _, _, hd2⟩ := ih2 hΓ; exact ⟨h1, h2, hp, .proofIrrel hdp hd1 hd2⟩
  | extra hdf hlen hwf hok =>
    have hmap : List.map (VLevel.eval v) _ = List.map (VLevel.eval v0) _ :=
      List.map_congr_left fun l hl => vLevel_eval_eq_of_wf0 (hwf l hl) v v0
    exact ⟨VExpr.levelWF_instL _ hwf, VExpr.levelWF_instL _ hwf, VExpr.levelWF_instL _ hwf,
      .extra hdf hlen (fun l hl => VLevel.wf_mono (Nat.zero_le U) (hwf l hl))
        (by rw [hmap]; exact hok)⟩

private theorem lkenvV2Nb5Kissat_finds :
    (lkenvV2Nb5Kissat.find? (lkStrName1 "True") = some (.inductInfo
      { toConstantVal := { name := lkStrName1 "True", levelParams := [], type := .sort .zero }
      , numParams := 0, numIndices := 0, all := [lkStrName1 "True"]
      , ctors := [lkStrName2 "True" "intro"], numNested := 0, isRec := false, isUnsafe := false
      , isImpredicative := true, isK := false, hasProjections := false, hasEta := false
      , hasLargeElim := true, isReflexive := false })) ∧
    (lkenvV2Nb5Kissat.find? (lkStrName2 "True" "intro") = some (.ctorInfo
      { toConstantVal :=
          { name := lkStrName2 "True" "intro", levelParams := []
          , type := .const (lkStrName1 "True") [] }
      , induct := lkStrName1 "True", cidx := 0, numParams := 0, numFields := 0
      , isUnsafe := false })) ∧
    (∃ ci : LkConstInfo, lkenvV2Nb5Kissat.find? lkV2BaMkName = some ci) ∧
    (lkenvV2Nb5Kissat.findDefn? lkV2EvalNbName = some
      { toConstantVal := { name := lkV2EvalNbName, levelParams := [], type := .sort .zero }
      , value := .lam .anonymous (.sort .zero) (.lam .anonymous (.sort .zero)
          (.lam .anonymous (.sort .zero) (.lam .anonymous (.sort .zero)
            (.lam .anonymous (.sort .zero) (.lit (.natVal 20)) .default)
            .default) .default) .default) .default
      , hints := .abbrevHint, safety := .safeDef, all := [] }) := by
  have h12 : (lkStrName1 "True" == lkStrName2 "True" "intro") = false :=
    lkName_beq_false (lkStrName_ne_str (by decide : "True" ≠ "intro"))
  have h13 : (lkStrName1 "True" == lkV2BaMkName) = false :=
    lkName_beq_false (lkStrName_ne_str (by decide : "True" ≠ "mk"))
  have h23 : (lkStrName2 "True" "intro" == lkV2BaMkName) = false :=
    lkName_beq_false (lkStrName_ne_str (by decide : "intro" ≠ "mk"))
  have h14 : (lkStrName1 "True" == lkV2EvalNbName) = false :=
    lkName_beq_false (lkStrName_ne_str (by decide : "True" ≠ "evalNativeBinRc"))
  have h24 : (lkStrName2 "True" "intro" == lkV2EvalNbName) = false :=
    lkName_beq_false (lkStrName_ne_str (by decide : "intro" ≠ "evalNativeBinRc"))
  have h34 : (lkV2BaMkName == lkV2EvalNbName) = false :=
    lkName_beq_false (lkStrName_ne_str (by decide : "mk" ≠ "evalNativeBinRc"))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lkenvV2Nb5Kissat, LkEnv.find?]
  · simp [lkenvV2Nb5Kissat, LkEnv.find?, h12]
  · refine ⟨.ctorInfo
      { toConstantVal := { name := lkV2BaMkName, levelParams := [], type := .sort .zero }
      , induct := lkStrName1 "ByteArray", cidx := 0, numParams := 0, numFields := 0
      , isUnsafe := false }, ?_⟩
    simp [lkenvV2Nb5Kissat, LkEnv.find?, h13, h23]
  · simp [LkEnv.findDefn?, lkenvV2Nb5Kissat, LkEnv.find?, h14, h24, h34]

private theorem lkDefEq_v2_evalNb_20 (a0 a1 a2 a3 a4 : LkExpr) :
    LkDefEqRel lkenvV2Nb5Kissat
      (lkMkAppSpine (.const lkV2EvalNbName []) [a0, a1, a2, a3, a4]) (.lit (.natVal 20)) := by
  let args : List LkExpr := [a0, a1, a2, a3, a4]
  let t0 := LkExpr.sort .zero
  let val20 : LkExpr :=
    .lam .anonymous t0 (.lam .anonymous t0 (.lam .anonymous t0
      (.lam .anonymous t0 (.lam .anonymous t0 (.lit (.natVal 20)) .default)
        .default) .default) .default) .default
  have hUnf : lkUnfoldDefnPure lkenvV2Nb5Kissat
      (lkMkAppSpine (.const lkV2EvalNbName []) args) = some (lkMkAppSpine val20 args) := by
    have hfd := lkenvV2Nb5Kissat_finds.2.2.2
    have hsp : lkAppSpine (lkMkAppSpine (.const lkV2EvalNbName []) args) =
        (.const lkV2EvalNbName [], args) := rfl
    rw [lkUnfoldDefnPure, hsp]; dsimp only; rw [hfd]; rfl
  have hBeta : LkWhnfStep lkenvV2Nb5Kissat (lkMkAppSpine val20 args) (.lit (.natVal 20)) := by
    have h := LkWhnfStep.betaMany (env := lkenvV2Nb5Kissat) val20 (.lit (.natVal 20)) args 5
      (by decide) (by simp [args]) (by simp [args, val20, lkPeelLams])
    simpa [args, LkExpr.instantiatePure, lkMkAppSpine] using h
  exact .whnfL (.step (.delta _ _ hUnf) (.step hBeta (.refl _))) (.refl _)

/-- Concrete `VEnvFaithfulQbe3.{10} (≤ 8)` inhabitant on `(v2KissatQbe3Names, v2KissatQbe3Codec,
budV2Nb5Kissat8, envV2Nb5Kissat)`! -/
theorem nv_envV2Nb5Kissat_faithfulQbe3 :
    VEnvFaithfulQbe3.{10} (fun k => k ≤ 8) v2KissatQbe3Names v2KissatQbe3Codec
      budV2Nb5Kissat8 envV2Nb5Kissat where
  has_eq := by
    have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
    have h0 := nv_envQbe3Witness_faithful_bounded8.has_eq
    cases heq : envQbe3Witness.constants vNameEq with
    | none => rw [heq] at h0; cases h0
    | some _ => rw [hExt.2.1.1 _ _ heq]; rfl
  has_bool := by
    have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
    have h0 := nv_envQbe3Witness_hasBool_bud8
    exact
      { bool_const := hExt.2.1.1 _ _ h0.bool_const, false_const := hExt.2.1.1 _ _ h0.false_const
      , true_const := hExt.2.1.1 _ _ h0.true_const, rec_const := hExt.2.1.1 _ _ h0.rec_const
      , iota_false := hExt.2.1.2 _ h0.iota_false, iota_true := hExt.2.1.2 _ h0.iota_true
      , ok_bool := hExt.2.2.1 _ _ h0.ok_bool, ok_false := hExt.2.2.1 _ _ h0.ok_false
      , ok_true := hExt.2.2.1 _ _ h0.ok_true, ok_rec1 := hExt.2.2.1 _ _ h0.ok_rec1
      , ok_iota_false1 := hExt.2.2.2 _ _ h0.ok_iota_false1
      , ok_iota_true1 := hExt.2.2.2 _ _ h0.ok_iota_true1 }
  has_nat := by
    have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
    have h0 := nv_envQbe3Witness_faithful_bounded8.has_nat
    exact
      { nat_const := hExt.2.1.1 _ _ h0.nat_const, zero_const := hExt.2.1.1 _ _ h0.zero_const
      , succ_const := hExt.2.1.1 _ _ h0.succ_const, rec_const := hExt.2.1.1 _ _ h0.rec_const
      , ok_nat := hExt.2.2.1 _ _ h0.ok_nat, ok_zero := hExt.2.2.1 _ _ h0.ok_zero
      , ok_succ := hExt.2.2.1 _ _ h0.ok_succ, ok_rec0 := hExt.2.2.1 _ _ h0.ok_rec0 }
  singleton_uninhabited_of_not := by
    intro H M hcl hM hCanEq mod fn b0 b1 b2 _ hnot hEx
    have hnot5 : ¬ (isBvSolveMod mod = true ∧ (fn == "bv_solve_bytes_buf") = true ∧
        (b0 == kissatUnsatBA) = true ∧ (b1 == kissatFuelBA) = true ∧
        (b2 == zeroByteArray 8192) = true) := by
      rintro ⟨hm, hs, h0, h1, h2⟩
      have hm' : mod = bvSolveVerifiedBin.unit.mod := by
        unfold isBvSolveMod at hm; split at hm
        · assumption
        · cases hm
      have hs' := beq_iff_eq.mp hs; have h0' := beq_iff_eq.mp h0
      have h1' := beq_iff_eq.mp h1; have h2' := beq_iff_eq.mp h2
      subst hm' hs' h0' h1' h2'; exact hnot bvSolve_kissatUnsat_8K_qbe3WpSingleton
    have hS := ((isDefEqB_v2_qbe3Sing_reduce (U := 0) (v := fun _ => 0)
      mod fn b0 b1 b2).sound hcl hM .nil).2.2
    simp only [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] at hS
    rw [(H.sEq_USetoid.mp hS).2] at hEx
    exact v2_qbe3Sing_uninhabited_of_false
      (c0 := isBvSolveMod mod) (c1 := fn == "bv_solve_bytes_buf")
      (c2 := b0 == kissatUnsatBA) (c3 := b1 == kissatFuelBA)
      (c4 := b2 == zeroByteArray 8192) hM hCanEq hnot5 hEx
  evalQbe3Wp_defEq := by
    intro mod fn b0 b1 b2 hwp h' hty U v
    obtain ⟨hcl, _, M, hM, _, hhooks⟩ :=
      wfStd3B_model_exists boundedHierarchy8 nv_envV2Nb5Kissat_wfStd3B8
    have hCanEq : HasCanonicalEq boundedHierarchy8 M :=
      (hhooks.1 (by
        have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
        have h0 := nv_envQbe3Witness_faithful_bounded8.has_eq
        cases heq : envQbe3Witness.constants vNameEq with
        | none => rw [heq] at h0; cases h0
        | some _ => rw [hExt.2.1.1 _ _ heq]; rfl)).1
    have h5 : isBvSolveMod mod = true ∧ (fn == "bv_solve_bytes_buf") = true ∧
        (b0 == kissatUnsatBA) = true ∧ (b1 == kissatFuelBA) = true ∧
        (b2 == zeroByteArray 8192) = true := Classical.byContradiction fun hnot5 => by
      have hTy2 := IsDefEqB.defeq (by simp [VLevel.eval])
        (isDefEqB_v2_qbe3Sing_reduce (U := 0) (v := fun _ => 0) mod fn b0 b1 b2) hty
      have hsd := hTy2.sound hcl hM .nil
      exact v2_qbe3Sing_uninhabited_of_false
        (c0 := isBvSolveMod mod) (c1 := fn == "bv_solve_bytes_buf")
        (c2 := b0 == kissatUnsatBA) (c3 := b1 == kissatFuelBA)
        (c4 := b2 == zeroByteArray 8192) hM hCanEq hnot5 ⟨_, hsd.2.1.sEq_mem_left hsd.2.2⟩
    have hm' : mod = bvSolveVerifiedBin.unit.mod := by
      have hm := h5.1; unfold isBvSolveMod at hm; split at hm
      · assumption
      · cases hm
    have hs' : fn = bvSolveVerifiedBin.fn := beq_iff_eq.mp h5.2.1
    have h0' := beq_iff_eq.mp h5.2.2.1
    have h1' := beq_iff_eq.mp h5.2.2.2.1; have h2' := beq_iff_eq.mp h5.2.2.2.2
    subst hm' hs' h0' h1' h2'
    have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
    have hC := qbe3Base_consts hExt.2.1 hExt.2.2
    have hBt : ∀ c, HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
        (vBoolCtor c) (.const vNameBool []) := fun c => by
      cases c with
      | false => exact hasTypeB_const0 hC.2.2.2.2.1.1 hC.2.2.2.2.1.2
      | true => exact hasTypeB_const0 hC.2.2.2.2.2.1.1 hC.2.2.2.2.2.1.2
    have hModTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
        (v2KissatQbe3Codec.vMod bvSolveVerifiedBin.unit.mod) (.const vNameBool []) :=
      appDF_nd (appDF_nd (hasTypeB_const0 hC.2.2.2.2.2.2.1.1 hC.2.2.2.2.2.2.1.2) (hBt _))
        (hasTypeB_vModPayloadProp hExt.2.1 hExt.2.2 bvSolveVerifiedBin.unit.mod)
    have hSymTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
        (v2KissatQbe3Codec.vSym bvSolveVerifiedBin.fn) (.const vNameBool []) :=
      appDF_nd (appDF_nd (hasTypeB_const0 hC.2.2.2.2.2.2.2.1.1 hC.2.2.2.2.2.2.2.1.2) (hBt _))
        (v2_vNatProp_ty hExt.2.1 hExt.2.2 _ [])
    have hTyU :=
      (isDefEqB_of_U0 nv_envV2Nb5Kissat_wfStd3B8.closed hty (fun _ h => nomatch h) U v).2.2.2
    have hOutEq : evalQbe3Wp bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA (zeroByteArray 8192) hwp = qbe3OutKissat20 := rfl
    rw [hOutEq]
    exact isDefEqB_v2_qbe3Eval_beta
      (v2KissatQbe3Codec.vMod_wf bvSolveVerifiedBin.unit.mod).2
      (v2KissatQbe3Codec.vSym_wf bvSolveVerifiedBin.fn).2
      (v2KissatQbe3Codec.vBytes_wf kissatUnsatBA).2
      (v2KissatQbe3Codec.vBytes_wf kissatFuelBA).2
      (v2KissatQbe3Codec.vBytes_wf (zeroByteArray 8192)).2
      hModTy hSymTy (hasTypeB_v2_vBytes kissatUnsatBA)
      (hasTypeB_v2_vBytes kissatFuelBA) (hasTypeB_v2_vBytes (zeroByteArray 8192)) hTyU

/-- **Concrete, Positively-Inhabited `V2Nb5EnvPinnedFaithfulB8` on `[bvSolveVerifiedBin]`**
(`0` hypotheses, `<= std3`)! -/
theorem nv_v2Nb5EnvPinnedFaithfulB8_kissat :
    V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
      lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
      budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat := by
  have hExactOfTy : ∀ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h' : VExpr),
      HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat 0 (fun _ => 0) [] h'
        (vV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec symBs b0 b1 workCap) →
      b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = 8192 := by
    intro symBs b0 b1 workCap h' hty
    obtain ⟨hcl, _, M, hM, _, hhooks⟩ :=
      wfStd3B_model_exists boundedHierarchy8 nv_envV2Nb5Kissat_wfStd3B8
    have hCanEq : HasCanonicalEq boundedHierarchy8 M :=
      (hhooks.1 nv_envV2Nb5Kissat_faithfulQbe3.has_eq).1
    have h3 : (b0 == kissatUnsatBA) = true ∧ (b1 == kissatFuelBA) = true ∧
        (workCap == 8192) = true := Classical.byContradiction fun hnot3 => by
      have hTy2 := IsDefEqB.defeq (by simp [VLevel.eval])
        (isDefEqB_v2_nbWp_reduce (U := 0) (v := fun _ => 0) symBs b0 b1 workCap) hty
      have hsd := hTy2.sound hcl hM .nil
      exact v2_qbe3Sing_uninhabited_of_false
        (c0 := b0 == kissatUnsatBA) (c1 := b1 == kissatFuelBA) (c2 := workCap == 8192)
        (c3 := true) (c4 := true) hM hCanEq (fun ⟨a, b, c, _, _⟩ => hnot3 ⟨a, b, c⟩)
        ⟨_, hsd.2.1.sEq_mem_left hsd.2.2⟩
    exact ⟨beq_iff_eq.mp h3.1, beq_iff_eq.mp h3.2.1, beq_iff_eq.mp h3.2.2⟩
  refine ⟨nv_envV2Nb5Kissat_wfStd3B8, nv_envV2Nb5Kissat_faithfulQbe3, lkenvV2Nb5Kissat_finds.2.2.1,
    ?_, ?_, ?_⟩
  · intro bin hmem symBs _ b0 b1 workCap h' hty
    simp only [List.mem_singleton] at hmem; subst hmem
    obtain ⟨rfl, rfl, rfl⟩ := hExactOfTy symBs b0 b1 workCap h' hty
    have hRed := isDefEqB_v2_qbe3Sing_reduce (U := 0) (v := fun _ => 0)
      bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA (zeroByteArray 8192)
    have hMTrue : isBvSolveMod bvSolveVerifiedBin.unit.mod = true := by unfold isBvSolveMod; simp
    have hSTrue : (bvSolveVerifiedBin.fn == "bv_solve_bytes_buf") = true := by
      dsimp only [bvSolveVerifiedBin]; decide
    rw [hMTrue, hSTrue, beq_self_eq_true, beq_self_eq_true, beq_self_eq_true] at hRed
    exact ⟨.const vNameTrueIntro [],
      .defeq (by simp [VLevel.eval]) (.symm hRed) hasTypeB_v2_qbe3Sing_true5⟩
  · intro bin hmem symBs _ b0 b1 workCap hwp h' hty U v
    simp only [List.mem_singleton] at hmem; subst hmem
    obtain ⟨rfl, rfl, rfl⟩ := hExactOfTy symBs b0 b1 workCap h' hty
    rw [bvSolve_kissatUnsat_evalNativeBinRc_20]
    have hExt := nv_envV2Nb5Kissat_wfStd3B8_ext
    have hC := qbe3Base_consts hExt.2.1 hExt.2.2
    have hBaMkC : envV2Nb5Kissat.constants vNameV2BaMk = some ⟨0, .forallE vV2T3 vV2T3⟩ := by
      rw [v2_env_const_skip5
        (vName_ne_of_root' (a := vNameV2BaMk) (b := vNameV2EvalNb) rfl rfl (by decide))
        (vName_ne_of_root' (a := vNameV2BaMk) (b := vNameV2NbWp) rfl rfl (by decide))
        (vName_ne_of_root' (a := vNameV2BaMk) (b := vNameV2Qbe3Eval) rfl rfl (by decide))
        (vName_ne_of_root' (a := vNameV2BaMk) (b := vNameV2Qbe3Sing) rfl rfl (by decide))
        (vName_ne_of_root' (a := vNameV2BaMk) (b := vNameV2Tag3) rfl rfl (by decide)),
        envK6, addMonoDefnEnv_constants_self]
    have hOkBaMk : budV2Nb5Kissat8.okConst vNameV2BaMk [] :=
      Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
        Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide),
          Or.inr ⟨vName_ne_of_root' rfl rfl (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩⟩⟩
    have hBaTy : ∀ a, HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
        (vV2BaMkApp (v2KissatNbCodec.vSizedBytesNat a)) vV2T3 := fun a =>
      appDF_nd (hasTypeB_const0 hBaMkC hOkBaMk) (hasTypeB_v2_vBytes a)
    have hWTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
        (v2KissatNbCodec.vNat 8192) (.const vNameBool []) :=
      appDF_nd (appDF_nd (hasTypeB_const0 hC.2.2.2.2.2.2.2.1.1 hC.2.2.2.2.2.2.2.1.2)
        (hasTypeB_const0 hC.2.2.2.2.2.1.1 hC.2.2.2.2.2.1.2))
        (v2_vNatProp_ty hExt.2.1 hExt.2.2 8192 [])
    have hTyU :=
      (isDefEqB_of_U0 nv_envV2Nb5Kissat_wfStd3B8.closed hty (fun _ h => nomatch h) U v).2.2.2
    have hSCl : (trStrLit symBs).ClosedN 0 := by
      have hxs : ∀ cps : List Nat,
          (cps.foldr (fun cp acc =>
            VExpr.app (.app (.app (.const vNameListCons [.zero]) (.const vNameChar []))
              (.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
            (.app (.const vNameListNil [.zero]) (.const vNameChar []))).ClosedN 0 := by
        intro cps; induction cps with
        | nil => exact ⟨trivial, trivial⟩
        | cons cp _ ih => exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, (trNatLit_wf 0 0 cp).2⟩⟩, ih⟩
      exact ⟨trivial, hxs (lkUtf8CodePoints symBs)⟩
    exact isDefEqB_v2_evalNb_beta hSCl
      ⟨trivial, (v2KissatNbCodec.vSizedBytesNat_wf kissatUnsatBA).2⟩
      ⟨trivial, (v2KissatNbCodec.vSizedBytesNat_wf kissatFuelBA).2⟩
      (v2KissatNbCodec.vNat_wf 8192).2
      (hasTypeB_v2_trStrLit symBs) (hBaTy kissatUnsatBA) (hBaTy kissatFuelBA) hWTy hTyU
  · intro bin hmem symBs _ b0 b1 workCap hwp h _ hgate
    simp only [List.mem_singleton] at hmem; subst hmem
    obtain ⟨h', ty', _, htrTy, htyB, _⟩ := hgate
    rw [trExprS_v2Nb5ExpectedType_inv htrTy] at htyB
    obtain ⟨rfl, rfl, rfl⟩ := hExactOfTy symBs b0 b1 workCap h' htyB
    rw [bvSolve_kissatUnsat_evalNativeBinRc_20]
    exact lkDefEq_v2_evalNb_20 _ _ _ _ _

/-- **Positive Proof-Gate Habitation (`lkQbe3ProofGateB8`)** for `True.intro` on
`(bv_solve_bytes_buf, kissatUnsatBA, kissatFuelBA, 8192)` (`0` hypotheses!). -/
theorem nv_v2Nb5_kissat_proofGate :
    lkQbe3ProofGateB8 budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat true
      (.const (lkStrName2 "True" "intro") [])
      (lkV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec
        "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192) := by
  have hNatPropTr : ∀ (n : Nat) (Δ : VLCtx), TrExprS envV2Nb5Kissat lkenvV2Nb5Kissat [] Δ
      (lkNatProp n) (vNatProp n) := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Δ; unfold lkNatProp vNatProp; split
      · exact .const (us := []) rfl
      · rename_i hne
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
        have hbit : TrExprS envV2Nb5Kissat lkenvV2Nb5Kissat [] Δ
            (if n % 2 == 0 then lkProp0 else lkProp1)
            (if n % 2 == 0 then vProp0 else vProp1) := by
          split <;> exact .const (us := []) rfl
        exact .forallE hbit (ih _ hlt _)
  have hBoolTr : ∀ c : Bool, TrExprS envV2Nb5Kissat lkenvV2Nb5Kissat [] .empty
      (Accel.Qbe3WpKernelSound.lkBoolConst c) (vBoolCtor c) := fun c => by
    cases c <;> exact .const (us := []) rfl
  have hBytesTr : ∀ a, TrExprS envV2Nb5Kissat lkenvV2Nb5Kissat [] .empty
      (v2KissatNbCodec.lkSizedBytesNat a) (v2KissatNbCodec.vSizedBytesNat a) := fun a =>
    .app (.app (.app (.app (.const (us := []) rfl) (hBoolTr _)) (hBoolTr _)) (hBoolTr _))
      (hNatPropTr _ _)
  have hTrTy : TrExprS envV2Nb5Kissat lkenvV2Nb5Kissat [] .empty
      (lkV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec
        "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192)
      (vV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec
        "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192) :=
    .app (.app (.app (.app (.const (us := []) rfl) .lit)
        (.app (.const (us := []) rfl) (hBytesTr kissatUnsatBA)))
      (.app (.const (us := []) rfl) (hBytesTr kissatFuelBA)))
      (.app (.app (.const (us := []) rfl) (hBoolTr _)) (hNatPropTr 8192 _))
  have hRed := isDefEqB_v2_nbWp_reduce (U := 0) (v := fun _ => 0)
    "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192
  rw [beq_self_eq_true, beq_self_eq_true, show (8192 == 8192) = true from rfl] at hRed
  have hTy : HasTypeB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat 0 (fun _ => 0) []
      (.const vNameTrueIntro [])
      (vV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec
        "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192) :=
    .defeq (by simp [VLevel.eval]) (.symm hRed) hasTypeB_v2_qbe3Sing_true5
  have hStd3 : LkExprClosedStd3 lkenvV2Nb5Kissat (.const (lkStrName2 "True" "intro") []) := by
    refine ⟨rfl, fun nm ⟨nm0, hmem0, hreach⟩ => ?_⟩
    simp only [lkExprConsts, List.mem_singleton] at hmem0; subst hmem0
    have hInPair : ∀ a b, (a = lkStrName2 "True" "intro" ∨ a = lkStrName1 "True") →
        LkConstReach lkenvV2Nb5Kissat a b →
        b = lkStrName2 "True" "intro" ∨ b = lkStrName1 "True" := fun a b ha hr => by
      induction hr with
      | refl => exact ha
      | step hstep _ ih =>
        obtain ⟨ci, hfind, hdep⟩ := hstep
        rcases ha with rfl | rfl
        · rw [lkenvV2Nb5Kissat_finds.2.1] at hfind
          injection hfind with hci; subst hci
          rcases hdep with hd | ⟨e, he, hmem⟩
          · simp [lkConstInfoDirectNames] at hd; exact ih (Or.inr hd)
          · simp [lkConstInfoDeclExprs] at he; subst he
            simp [lkExprConsts] at hmem; exact ih (Or.inr hmem)
        · rw [lkenvV2Nb5Kissat_finds.1] at hfind
          injection hfind with hci; subst hci
          rcases hdep with hd | ⟨e, he, hmem⟩
          · simp [lkConstInfoDirectNames] at hd; exact ih hd
          · simp [lkConstInfoDeclExprs] at he; subst he; simp [lkExprConsts] at hmem
    have hNotQuot : ∀ (p : LkName) (s : String), s ≠ "Quot" → s ≠ "mk" → s ≠ "lift" → s ≠ "ind" →
        ¬ lkNameIsQuotPrimitive (LkName.str p s.toUTF8.toList) := fun p s h1 h2 h3 h4 hq => by
      rcases hq with h | h | h | h
      · exact lkStrName_ne_str h1 h
      · exact lkStrName_ne_str h2 h
      · exact lkStrName_ne_str h3 h
      · exact lkStrName_ne_str h4 h
    rcases hInPair _ nm (Or.inl rfl) hreach with rfl | rfl
    · have hnq := hNotQuot (lkStrName1 "True") "intro" (by decide) (by decide) (by decide)
        (by decide)
      exact ⟨_, lkenvV2Nb5Kissat_finds.2.1, ⟨rfl, hnq, hnq⟩,
        fun e he => by simp [lkConstInfoDeclExprs] at he; subst he; rfl⟩
    · have hnq := hNotQuot .anonymous "True" (by decide) (by decide) (by decide) (by decide)
      exact ⟨_, lkenvV2Nb5Kissat_finds.1, ⟨rfl, hnq, hnq⟩,
        fun e he => by simp [lkConstInfoDeclExprs] at he; subst he; rfl⟩
  exact ⟨rfl, .const vNameTrueIntro [], _, .const (us := []) rfl, hTrTy, hTy, hStd3⟩

/-- **Live `MR 129` `v2Nb5_cb_sound_bvSolve_bounded8` Invocation on `bs_kissat` (`= 20#64`!):**
feeds `nv_v2Nb5EnvPinnedFaithfulB8_kissat`, `V2SymMatchesBin`, and `nv_v2Nb5_kissat_proofGate`
straight into `MR 129`'s `v2Nb5_cb_sound_bvSolve_bounded8` to return **`20#64`** with both
Layer-1A `IsDefEqB (≤ 8)` and `LkDefEqRel`! -/
theorem v2Nb5_kissat_bvSolve_sound_20 :
    ∃ (hwpSem : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA (zeroByteArray 8192)) (h' : VExpr),
      (20 : UInt64) = evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 hwpSem ∧
      TrExprS envV2Nb5Kissat lkenvV2Nb5Kissat [] .empty
        (.const (lkStrName2 "True" "intro") []) h' ∧
      (∀ U v, IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
        (vV2Nb5TriggerExpr lkV2EvalNbName v2KissatNbCodec
          "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192 h')
        (vV2Nb5OutExpr 20) vV2Nb5OutType) ∧
      LkDefEqRel lkenvV2Nb5Kissat
        (lkV2Nb5TriggerExpr lkV2EvalNbName v2KissatNbCodec
          "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192
          (.const (lkStrName2 "True" "intro") []))
        (lkV2Nb5OutExpr 20) := by
  have hfit : kissatUnsatBA.size + kissatFuelBA.size + 8192 ≤ qbe3MaxBytes := by
    rw [kissatUnsatBA_size, kissatFuelBA_size]; decide
  have hrcMatch : ∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin
      kissatUnsatBA kissatFuelBA 8192 rc' → (20 : UInt64) = rc' := fun rc' hsi =>
    (evalNativeBinRc_eq_of_alignedSlabIndep bvSolve_kissatUnsat_alignedSlabIndep_20
      bvSolve_kissatUnsat_8K_qbe3WpSingleton).symm.trans
      (evalNativeBinRc_eq_of_alignedSlabIndep hsi bvSolve_kissatUnsat_8K_qbe3WpSingleton)
  have hSym : V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin :=
    Or.inl (by dsimp only [bvSolveVerifiedBin]; decide)
  exact v2Nb5_cb_sound_bvSolve_bounded8 nv_v2Nb5EnvPinnedFaithfulB8_kissat
    hSym hfit nv_v2Nb5_kissat_proofGate hrcMatch

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 nv_envV2Nb5Kissat_faithfulQbe3
#assert_std3 nv_v2Nb5EnvPinnedFaithfulB8_kissat
#assert_std3 nv_v2Nb5_kissat_proofGate
#assert_std3 v2Nb5_kissat_bvSolve_sound_20

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5
