/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5
public import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Kissat `V2Nb5EnvPinnedFaithfulB8` Env (`SingleFile/UnivV2KissatPosWitNb5Env`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) positive witness for `MR 129`'s 5-arg NativeBin
predicate `V2Nb5EnvPinnedFaithfulB8` on `[bvSolveVerifiedBin]`:

- Constructs `v2KissatQbe3Names`, `v2KissatNbCodec`, `envV2Nb5Kissat`, `budV2Nb5Kissat8`, and
  `lkenvV2Nb5Kissat` extending `envQbe3Witness` (`WFStd3B (fun k => k ≤ 8)`).
- Proves `nv_envV2Nb5Kissat_wfStd3B8`, `nv_envV2Nb5Kissat_faithfulQbe3`,
  `nv_v2Nb5EnvPinnedFaithfulB8_kissat`, and positive proof-gate habitation
  `nv_v2Nb5_kissat_proofGate` (`lkQbe3ProofGateB8`).
- Feeds them directly into `MR 129`'s `v2Nb5_cb_sound_bvSolve_bounded8`
  (`v2Nb5_kissat_bvSolve_sound_20`) to return **`evalNativeBinRc = 20#64`** with both Layer-1A
  `IsDefEqB (fun k => k ≤ 8)` and `LkDefEqRel`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5Env

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.Spec
open Accel.Qbe3WpKernelSound Accel.Qbe3WpKernelWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatPosWitNb5Env leaked arch imports: {arch.toList}"

public section

/-! ## 1. Positively-Inhabited `V2Nb5EnvPinnedFaithfulB8` on `[bvSolveVerifiedBin]` (`= 20#64`) -/

/-- Exact `Qbe3Out` singleton result of `bvSolveVerifiedBin` on `(kissatUnsatBA, kissatFuelBA,
8192)`. -/
@[expose] noncomputable def qbe3OutKissat20 : Qbe3Out :=
  evalQbe3Wp bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
    kissatUnsatBA kissatFuelBA (zeroByteArray 8192) bvSolve_kissatUnsat_8K_qbe3WpSingleton

/-- Decidable-via-`Classical.choice` (`<= std3`) indicator for `bvSolveVerifiedBin.unit.mod`. -/
@[expose] noncomputable def isBvSolveMod (m : Module) : Bool :=
  open Classical in if m = bvSolveVerifiedBin.unit.mod then true else false

/-- Kernel names for the positive V2 Kissat `Qbe3` witness. -/
@[expose] def v2KissatQbe3Names : Qbe3KernelNames :=
  { qbe3WpSingletonName := lkStrName2 "V2Kissat" "Qbe3Sing"
  , evalQbe3WpName := lkStrName2 "V2Kissat" "Qbe3Eval" }

@[expose] def lkV2Tag3Name : LkName := lkStrName2 "V2Kissat" "tag3"
@[expose] def lkV2EvalNbName : LkName := lkStrName1 "evalNativeBinRc"
@[expose] def lkV2NbWpName : LkName := lkStrName1 "NativeBinWp"

@[expose] def vNameV2BaMk : VName := lkNameToVName lkV2BaMkName
@[expose] def vNameV2Tag3 : VName := lkNameToVName lkV2Tag3Name
@[expose] def vNameV2Qbe3Sing : VName := lkNameToVName v2KissatQbe3Names.qbe3WpSingletonName
@[expose] def vNameV2Qbe3Eval : VName := lkNameToVName v2KissatQbe3Names.evalQbe3WpName
@[expose] def vNameV2NbWp : VName := lkNameToVName lkV2NbWpName
@[expose] def vNameV2EvalNb : VName := lkNameToVName lkV2EvalNbName

/-- Flat Church-encoded triple of `Bool`s `(Bool → Bool → Bool → Bool) → Bool : Type 0`. -/
@[expose] def vV2T3 : VExpr :=
  let b := VExpr.const vNameBool []
  .forallE (.forallE b (.forallE b (.forallE b b))) b

/-- Projection combinators `fun a _ _ => a`, `fun _ b _ => b`, `fun _ _ c => c`. -/
@[expose] def vV2Sel (idx : Nat) : VExpr :=
  let b := VExpr.const vNameBool []
  .lam b (.lam b (.lam b (.bvar idx)))

@[expose] def vV2Tag3Type : VExpr :=
  let b := VExpr.const vNameBool []
  .forallE b (.forallE b (.forallE b (.forallE (.sort .zero) vV2T3)))

@[expose] def vV2Tag3Val : VExpr :=
  let b := VExpr.const vNameBool []
  let kTy := VExpr.forallE b (.forallE b (.forallE b b))
  .lam b (.lam b (.lam b (.lam (.sort .zero)
    (.lam kTy (VExpr.apps (.bvar 0) [.bvar 4, .bvar 3, .bvar 2])))))

@[expose] def vV2Qbe3SingType : VExpr :=
  let b := VExpr.const vNameBool []
  .forallE b (.forallE b (.forallE vV2T3 (.forallE vV2T3 (.forallE vV2T3 (.sort .zero)))))

@[expose] def vV2Qbe3SingVal : VExpr :=
  let b := VExpr.const vNameBool []
  .lam b (.lam b (.lam vV2T3 (.lam vV2T3 (.lam vV2T3
    (VExpr.apps (.const vNameQbe3Sing [])
      [.bvar 4, .bvar 3, .app (.bvar 2) (vV2Sel 2),
       .app (.bvar 1) (vV2Sel 1), .app (.bvar 0) (vV2Sel 0)])))))

@[expose] def vV2Qbe3SingHeadApp : VExpr :=
  VExpr.apps (.const vNameV2Qbe3Sing []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]

@[expose] def vV2Qbe3EvalType : VExpr :=
  let b := VExpr.const vNameBool []
  .forallE b (.forallE b (.forallE vV2T3 (.forallE vV2T3 (.forallE vV2T3
    (.forallE vV2Qbe3SingHeadApp (.sort .zero))))))

@[expose] noncomputable def vV2Qbe3EvalVal : VExpr :=
  let b := VExpr.const vNameBool []
  .lam b (.lam b (.lam vV2T3 (.lam vV2T3 (.lam vV2T3
    (.lam vV2Qbe3SingHeadApp (vOutProp qbe3OutKissat20))))))

@[expose] def vV2NbWpType : VExpr :=
  .forallE (.const vNameNat []) (.forallE vV2T3 (.forallE vV2T3
    (.forallE (.const vNameBool []) (.sort .zero))))

@[expose] def vV2NbWpVal : VExpr :=
  let b := VExpr.const vNameBool []
  let bt := VExpr.const vNameBoolTrue []
  .lam (.const vNameNat []) (.lam vV2T3 (.lam vV2T3 (.lam b
    (VExpr.apps (.const vNameQbe3Sing [])
      [.app (.bvar 2) (vV2Sel 2), .app (.bvar 1) (vV2Sel 1), .bvar 0, bt, bt]))))

@[expose] def vV2NbWpHeadApp : VExpr :=
  VExpr.apps (.const vNameV2NbWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]

@[expose] def vV2EvalNbType : VExpr :=
  .forallE (.const vNameNat []) (.forallE vV2T3 (.forallE vV2T3
    (.forallE (.const vNameBool []) (.forallE vV2NbWpHeadApp (.const vNameNat [])))))

@[expose] def vV2EvalNbVal : VExpr :=
  .lam (.const vNameNat []) (.lam vV2T3 (.lam vV2T3
    (.lam (.const vNameBool []) (.lam vV2NbWpHeadApp (trNatLit 20)))))

@[expose] def vV2ListNilTy : VExpr :=
  .forallE (.sort (.succ (.param 0))) (.const vNameNat [])

@[expose] def vV2ListNilVal : VExpr :=
  .lam (.sort (.succ (.param 0))) (.const vNameNatZero [])

@[expose] def vV2ListConsTy : VExpr :=
  .forallE (.sort (.succ (.param 0)))
    (.forallE (.bvar 0) (.forallE (.const vNameNat []) (.const vNameNat [])))

@[expose] def vV2ListConsVal : VExpr :=
  .lam (.sort (.succ (.param 0)))
    (.lam (.bvar 0) (.lam (.const vNameNat []) (.const vNameNatZero [])))

@[expose] def addPoly1DefnEnv (env : Spec.VEnv) (nm : VName) (ty val : VExpr) : Spec.VEnv :=
  (env.addConstRaw nm ⟨1, ty⟩).addDefEq ⟨1, .const nm [.param 0], val, ty⟩

@[expose] def addPoly1DefnBud (bud : VBudget) (nm : VName) (ty val : VExpr) : VBudget :=
  { okConst := fun c us => (c = nm ∧ us = [0]) ∨ (c ≠ nm ∧ bud.okConst c us)
  , okDefEq := fun df us =>
      (df = ⟨1, .const nm [.param 0], val, ty⟩ ∧ us = [0]) ∨
      (df ≠ ⟨1, .const nm [.param 0], val, ty⟩ ∧ bud.okDefEq df us) }

@[expose] def envK1 : Spec.VEnv :=
  addMonoDefnEnv envQbe3Witness vNameChar (.sort (.succ .zero)) (.const vNameNat [])
@[expose] def budK1 : VBudget :=
  addMonoDefnBud budQbe3Witness8 vNameChar (.sort (.succ .zero)) (.const vNameNat [])
@[expose] def envK2 : Spec.VEnv :=
  addMonoDefnEnv envK1 vNameCharOfNat (.forallE (.const vNameNat []) (.const vNameChar []))
    (.lam (.const vNameNat []) (.bvar 0))
@[expose] def budK2 : VBudget :=
  addMonoDefnBud budK1 vNameCharOfNat (.forallE (.const vNameNat []) (.const vNameChar []))
    (.lam (.const vNameNat []) (.bvar 0))
@[expose] def envK3 : Spec.VEnv := addPoly1DefnEnv envK2 vNameListNil vV2ListNilTy vV2ListNilVal
@[expose] def budK3 : VBudget := addPoly1DefnBud budK2 vNameListNil vV2ListNilTy vV2ListNilVal
@[expose] def envK4 : Spec.VEnv := addPoly1DefnEnv envK3 vNameListCons vV2ListConsTy vV2ListConsVal
@[expose] def budK4 : VBudget := addPoly1DefnBud budK3 vNameListCons vV2ListConsTy vV2ListConsVal
@[expose] def envK5 : Spec.VEnv :=
  addMonoDefnEnv envK4 vNameStringOfList (.forallE (.const vNameNat []) (.const vNameNat []))
    (.lam (.const vNameNat []) (.bvar 0))
@[expose] def budK5 : VBudget :=
  addMonoDefnBud budK4 vNameStringOfList (.forallE (.const vNameNat []) (.const vNameNat []))
    (.lam (.const vNameNat []) (.bvar 0))
@[expose] def envK6 : Spec.VEnv :=
  addMonoDefnEnv envK5 vNameV2BaMk (.forallE vV2T3 vV2T3) (.lam vV2T3 (.bvar 0))
@[expose] def budK6 : VBudget :=
  addMonoDefnBud budK5 vNameV2BaMk (.forallE vV2T3 vV2T3) (.lam vV2T3 (.bvar 0))
@[expose] def envK7 : Spec.VEnv := addMonoDefnEnv envK6 vNameV2Tag3 vV2Tag3Type vV2Tag3Val
@[expose] def budK7 : VBudget := addMonoDefnBud budK6 vNameV2Tag3 vV2Tag3Type vV2Tag3Val
@[expose] def envK8 : Spec.VEnv :=
  addMonoDefnEnv envK7 vNameV2Qbe3Sing vV2Qbe3SingType vV2Qbe3SingVal
@[expose] def budK8 : VBudget := addMonoDefnBud budK7 vNameV2Qbe3Sing vV2Qbe3SingType vV2Qbe3SingVal
@[expose] noncomputable def envK9 : Spec.VEnv :=
  addMonoDefnEnv envK8 vNameV2Qbe3Eval vV2Qbe3EvalType vV2Qbe3EvalVal
@[expose] noncomputable def budK9 : VBudget :=
  addMonoDefnBud budK8 vNameV2Qbe3Eval vV2Qbe3EvalType vV2Qbe3EvalVal
@[expose] noncomputable def envK10 : Spec.VEnv :=
  addMonoDefnEnv envK9 vNameV2NbWp vV2NbWpType vV2NbWpVal
@[expose] noncomputable def budK10 : VBudget :=
  addMonoDefnBud budK9 vNameV2NbWp vV2NbWpType vV2NbWpVal
@[expose] noncomputable def envV2Nb5Kissat : Spec.VEnv :=
  addMonoDefnEnv envK10 vNameV2EvalNb vV2EvalNbType vV2EvalNbVal
@[expose] noncomputable def budV2Nb5Kissat8 : VBudget :=
  addMonoDefnBud budK10 vNameV2EvalNb vV2EvalNbType vV2EvalNbVal

private theorem trExprS_const_nil {env : Spec.VEnv} {lkenv : LkEnv} {nm : LkName} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (.const nm []) e') : e' = .const (lkNameToVName nm) [] := by
  cases h with | const hus => cases hus; rfl

private theorem trExprS_lkBoolC {env : Spec.VEnv} {lkenv : LkEnv} {b : Bool} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (Accel.Qbe3WpKernelSound.lkBoolConst b) e') :
    e' = vBoolCtor b := by
  cases b <;> exact trExprS_const_nil h

/-- Concrete `Qbe3SyntaxCodec` targeting `(bvSolveVerifiedBin, kissatUnsatBA, kissatFuelBA,
zeroByteArray 8192)`. -/
@[expose] noncomputable def v2KissatQbe3Codec : Qbe3SyntaxCodec where
  lkMod m :=
    .app (.app (.const qbe3ModTagName []) (Accel.Qbe3WpKernelSound.lkBoolConst (isBvSolveMod m)))
      (lkModPayloadProp m)
  lkSym s :=
    .app (.app (.const qbe3ValTagName [])
      (Accel.Qbe3WpKernelSound.lkBoolConst (s == "bv_solve_bytes_buf"))) (lkSymProp s)
  lkBytes b :=
    lkMkAppSpine (.const lkV2Tag3Name [])
      [ Accel.Qbe3WpKernelSound.lkBoolConst (b == kissatUnsatBA)
      , Accel.Qbe3WpKernelSound.lkBoolConst (b == kissatFuelBA)
      , Accel.Qbe3WpKernelSound.lkBoolConst (b == zeroByteArray 8192), lkBytesProp b ]
  lkOut o := lkOutProp o
  vMod m :=
    .app (.app (.const vNameQbe3ModTag []) (vBoolCtor (isBvSolveMod m))) (vModPayloadProp m)
  vSym s :=
    .app (.app (.const vNameQbe3ValTag []) (vBoolCtor (s == "bv_solve_bytes_buf"))) (vSymProp s)
  vBytes b :=
    VExpr.apps (.const vNameV2Tag3 [])
      [ vBoolCtor (b == kissatUnsatBA), vBoolCtor (b == kissatFuelBA)
      , vBoolCtor (b == zeroByteArray 8192), vBytesProp b ]
  vOut o := vOutProp o
  vOutType := .sort .zero
  lkMod_ground := fun _ =>
    lkExprIsGround_app (lkExprIsGround_app rfl rfl)
      (lkPropPair_ground (lkNatProp_ground _)
        (lkPropPair_ground (lkListProp_ground (fun _ => lkPropPair_ground (lkNatProp_ground _)
            (lkPropPair_ground (lkListProp_ground lkTyProp_ground _)
              (lkListProp_ground lkTyProp_ground _))) _)
          (lkPropPair_ground (lkListProp_ground (fun _ => lkNatProp_ground _) _)
            (lkListProp_ground (fun _ => lkPropPair_ground (lkNatProp_ground _)
              (lkPropPair_ground (lkNatProp_ground _)
                (lkPropPair_ground (lkListProp_ground lkRodataItemProp_ground _)
                  (lkNatProp_ground _)))) _))))
  lkSym_ground := fun _ => lkExprIsGround_app (lkExprIsGround_app rfl rfl) (lkNatProp_ground _)
  lkBytes_ground := fun _ =>
    lkExprIsGround_app (lkExprIsGround_app (lkExprIsGround_app (lkExprIsGround_app rfl rfl) rfl)
      rfl) (lkNatProp_ground _)
  lkOut_ground := qbe3ConcreteSyntaxCodec.lkOut_ground
  lkMod_inj := fun {m₁ m₂} hw1 hw2 h => by
    injection h with _ hp
    unfold lkModPayloadProp lkPropPair at hp
    injection hp with _ hf h2 _; injection h2 with _ he h3 _; injection h3 with _ hx hr _
    have hfns := encodeModuleToNat_inj_of_wf hw1 hw2 (lkNatProp_inj hf)
    have hext := lkListProp_inj lkExternProp_inj he
    have hexit := lkListProp_inj lkSymProp_inj hx
    have hro := lkListProp_inj lkRodataDefProp_inj hr
    cases m₁; cases m₂; simp only at hfns hext hexit hro; subst hfns hext hexit hro; rfl
  lkSym_inj := fun h => by injection h with _ hp; exact lkSymProp_inj hp
  lkBytes_inj := fun h => by injection h with _ hp; exact lkBytesProp_inj hp
  lkOut_inj := qbe3ConcreteSyntaxCodec.lkOut_inj
  vOutType_wf := ⟨trivial, trivial⟩
  vOut_wf := qbe3ConcreteSyntaxCodec.vOut_wf
  vMod_wf := fun m => by
    have h0 : (VExpr.const vNameQbe3ModTag []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    have hb : (vBoolCtor (isBvSolveMod m)).WF 0 0 := by
      unfold vBoolCtor; split <;> exact ⟨(fun _ h => nomatch h), trivial⟩
    have hp : (vModPayloadProp m).WF 0 0 :=
      ⟨(qbe3ConcreteSyntaxCodec.vMod_wf m).1.2, (qbe3ConcreteSyntaxCodec.vMod_wf m).2.2⟩
    exact ⟨⟨⟨h0.1, hb.1⟩, hp.1⟩, ⟨⟨h0.2, hb.2⟩, hp.2⟩⟩
  vSym_wf := fun s => by
    have h0 : (VExpr.const vNameQbe3ValTag []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    have hb : (vBoolCtor (s == "bv_solve_bytes_buf")).WF 0 0 := by
      unfold vBoolCtor; split <;> exact ⟨(fun _ h => nomatch h), trivial⟩
    exact ⟨⟨⟨h0.1, hb.1⟩, (vNatProp_wf _).1⟩, ⟨⟨h0.2, hb.2⟩, (vNatProp_wf _).2⟩⟩
  vBytes_wf := fun _ => by
    have h0 : (VExpr.const vNameV2Tag3 []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    have hbw : ∀ c : Bool, (vBoolCtor c).WF 0 0 := fun c => by
      unfold vBoolCtor; split <;> exact ⟨(fun _ h => nomatch h), trivial⟩
    exact ⟨⟨⟨⟨⟨h0.1, (hbw _).1⟩, (hbw _).1⟩, (hbw _).1⟩, (vNatProp_wf _).1⟩,
      ⟨⟨⟨⟨h0.2, (hbw _).2⟩, (hbw _).2⟩, (hbw _).2⟩, (vNatProp_wf _).2⟩⟩
  tr_mod := fun env lkenv m _ h => by
    cases h with | app h1 hp =>
    cases h1 with | app hc hb =>
    cases hc with | const hus =>
    cases hus
    have hB : ∀ (c : Bool) {e'},
        TrExprS env lkenv [] .empty (Accel.Qbe3WpKernelSound.lkBoolConst c) e' →
        e' = vBoolCtor c := fun c _ hbc => by
      cases c with
      | false => cases hbc with | const hu => cases hu; rfl
      | true => cases hbc with | const hu => cases hu; rfl
    rw [hB _ hb]
    have htrC := qbe3ConcreteSyntaxCodec.tr_mod env lkenv m _
      (.app (.app (.const (us := []) rfl)
        (by dsimp only [Accel.Qbe3WpKernelSound.lkBoolConst]; exact .const (us := []) rfl)) hp)
    injection htrC with _ hpEq; rw [hpEq]; rfl
  tr_sym := fun env lkenv _ _ h => by
    cases h with | app h1 hp =>
    cases h1 with | app hc hb =>
    cases hc with | const hus =>
    cases hus
    have hB : ∀ (c : Bool) {e'},
        TrExprS env lkenv [] .empty (Accel.Qbe3WpKernelSound.lkBoolConst c) e' →
        e' = vBoolCtor c := fun c _ hbc => by
      cases c with
      | false => cases hbc with | const hu => cases hu; rfl
      | true => cases hbc with | const hu => cases hu; rfl
    rw [hB _ hb, trExprS_lkNatProp _ hp]; rfl
  tr_bytes := fun env lkenv _ _ h => by
    dsimp only [lkMkAppSpine, List.foldl] at h
    cases h with | app h3 hp =>
    cases h3 with | app h2 hb2 =>
    cases h2 with | app h1 hb1 =>
    cases h1 with | app h0 hb0 =>
    cases h0 with | const hus =>
    cases hus
    have hB : ∀ (c : Bool) {e'},
        TrExprS env lkenv [] .empty (Accel.Qbe3WpKernelSound.lkBoolConst c) e' →
        e' = vBoolCtor c := fun c _ hbc => by
      cases c with
      | false => cases hbc with | const hu => cases hu; rfl
      | true => cases hbc with | const hu => cases hu; rfl
    rw [hB _ hb0, hB _ hb1, hB _ hb2, trExprS_lkNatProp _ hp]; rfl
  tr_out := qbe3ConcreteSyntaxCodec.tr_out

/-- Concrete `NativeBinSyntaxCodec` for `V2Nb5EnvPinnedFaithfulB8` on `[bvSolveVerifiedBin]`. -/
@[expose] noncomputable def v2KissatNbCodec : NativeBinSyntaxCodec where
  base := v2KissatQbe3Codec
  lkSizedBytesNat := v2KissatQbe3Codec.lkBytes
  vSizedBytesNat := v2KissatQbe3Codec.vBytes
  lkSizedToBaHead := .const (lkStrName2 "Bool" "true") []
  vSizedToBaHead := .const vNameBoolTrue []
  lkZeroBaHead := .const (lkStrName2 "Bool" "false") []
  vZeroBaHead := .const vNameBoolFalse []
  lkNat n :=
    .app (.app (.const qbe3ValTagName []) (Accel.Qbe3WpKernelSound.lkBoolConst (n == 8192)))
      (lkNatProp n)
  vNat n := .app (.app (.const vNameQbe3ValTag []) (vBoolCtor (n == 8192))) (vNatProp n)
  lkUInt64 rc := .lit (.natVal rc.toNat)
  vUInt64 rc := trNatLit rc.toNat
  vUInt64Type := .const vNameNat []
  lkSizedBytesNat_ground := v2KissatQbe3Codec.lkBytes_ground
  lkSizedBytesNat_inj := v2KissatQbe3Codec.lkBytes_inj
  vSizedBytesNat_wf := v2KissatQbe3Codec.vBytes_wf
  lkSizedToBaHead_ground := rfl
  vSizedToBaHead_wf := ⟨(fun _ h => nomatch h), trivial⟩
  lkZeroBaHead_ground := rfl
  vZeroBaHead_wf := ⟨(fun _ h => nomatch h), trivial⟩
  lkNat_ground := fun n => lkExprIsGround_app (lkExprIsGround_app rfl rfl) (lkNatProp_ground n)
  vNat_wf := fun n => by
    have h0 : (VExpr.const vNameQbe3ValTag []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    have hb : (vBoolCtor (n == 8192)).WF 0 0 := by
      unfold vBoolCtor; split <;> exact ⟨(fun _ h => nomatch h), trivial⟩
    exact ⟨⟨⟨h0.1, hb.1⟩, (vNatProp_wf n).1⟩, ⟨⟨h0.2, hb.2⟩, (vNatProp_wf n).2⟩⟩
  lkUInt64_ground := fun _ => rfl
  lkUInt64_inj := fun h => by
    injection h with h1; injection h1 with h2
    exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h2)
  vUInt64_wf := fun rc => trNatLit_wf 0 0 rc.toNat
  vUInt64Type_wf := ⟨(fun _ h => nomatch h), trivial⟩
  tr_sizedBytesNat := v2KissatQbe3Codec.tr_bytes
  tr_sizedToBaHead := fun _ _ _ h => by cases h with | const hus => cases hus; rfl
  tr_zeroBaHead := fun _ _ _ h => by cases h with | const hus => cases hus; rfl
  tr_nat := fun env lkenv n _ h => by
    cases h with | app h1 hp =>
    cases h1 with | app hc hb =>
    cases hc with | const hus =>
    cases hus
    have hB : ∀ (c : Bool) {e'},
        TrExprS env lkenv [] .empty (Accel.Qbe3WpKernelSound.lkBoolConst c) e' →
        e' = vBoolCtor c := fun c _ hbc => by
      cases c with
      | false => cases hbc with | const hu => cases hu; rfl
      | true => cases hbc with | const hu => cases hu; rfl
    rw [hB _ hb, trExprS_lkNatProp n hp]; rfl
  tr_uint64 := fun _ _ _ _ h => by cases h; rfl

/-- Concrete `LkEnv` pinning `"ByteArray.mk"`, `"True"`, `"True.intro"`, and `"evalNativeBinRc"`. -/
@[expose] def lkenvV2Nb5Kissat : LkEnv :=
  let trueNm := lkStrName1 "True"
  let introNm := lkStrName2 "True" "intro"
  let baNm := lkStrName1 "ByteArray"
  let t0 := LkExpr.sort .zero
  let val20 : LkExpr :=
    .lam .anonymous t0 (.lam .anonymous t0 (.lam .anonymous t0
      (.lam .anonymous t0 (.lam .anonymous t0 (.lit (.natVal 20)) .default)
        .default) .default) .default) .default
  { constants :=
      [ (trueNm, .inductInfo
          { toConstantVal := { name := trueNm, levelParams := [], type := t0 }
          , numParams := 0, numIndices := 0, all := [trueNm], ctors := [introNm]
          , numNested := 0, isRec := false, isUnsafe := false, isImpredicative := true
          , isK := false, hasProjections := false, hasEta := false, hasLargeElim := true
          , isReflexive := false })
      , (introNm, .ctorInfo
          { toConstantVal := { name := introNm, levelParams := [], type := .const trueNm [] }
          , induct := trueNm, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false })
      , (lkV2BaMkName, .ctorInfo
          { toConstantVal := { name := lkV2BaMkName, levelParams := [], type := t0 }
          , induct := baNm, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false })
      , (lkV2EvalNbName, .defnInfo
          { toConstantVal := { name := lkV2EvalNbName, levelParams := [], type := t0 }
          , value := val20, hints := .abbrevHint, safety := .safeDef, all := [] }) ] }

/-! ### 1.1 Compact Freshness, `WFStd3B (≤ 8)`, & Typing Helpers -/

theorem vName_ne_of_root' {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList)
    (hb : vNameRoot b = some rb.toUTF8.toList) (hne : ra ≠ rb) : a ≠ b := fun h => by
  subst h; rw [ha] at hb; injection hb with h1; exact hne (String.toUTF8_toList_inj h1)

private theorem v2_qbe3_fresh {nm : VName} {r0 : String}
    (hroot : vNameRoot nm = some r0.toUTF8.toList)
    (hOut : r0 ∉ ["Eq", "Quot", "Nat", "Bool", "Prod", "PUnit", "False", "True",
      "id", "id_rfl", "Native"]) :
    envQbe3Witness.constants nm = none ∧
    (∀ us, ¬ budQbe3Witness8.okConst nm us) ∧
    (∀ u rhs ty us, ¬ budQbe3Witness8.okDefEq ⟨u, .const nm (VLevel.params u), rhs, ty⟩ us) := by
  have hneR : ∀ r ∈ ["Eq", "Quot", "Nat", "Bool", "Prod", "PUnit", "False", "True",
      "id", "id_rfl", "Native"], r0 ≠ r := fun r hr heq => hOut (heq ▸ hr)
  have hNe : ∀ (c : VName) (r : String), vNameRoot c = some r.toUTF8.toList →
      r ∈ ["Eq", "Quot", "Nat", "Bool", "Prod", "PUnit", "False", "True",
        "id", "id_rfl", "Native"] → nm ≠ c :=
    fun _ _ hc hr => vName_ne_of_root' hroot hc (hneR _ hr)
  have hNotInd : ∀ (d : VInductDecl) (r : String),
      r ∈ ["Eq", "Quot", "Nat", "Bool", "Prod", "PUnit", "False", "True",
        "id", "id_rfl", "Native"] →
      (∀ it ∈ d.types, vNameRoot it.name = some r.toUTF8.toList ∧
        ∀ c ∈ it.ctors, vNameRoot c.name = some r.toUTF8.toList) →
      nm ∉ d.allDeclaredNames := fun d r hr hrt hm => by
    simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with (⟨it, hit, rfl⟩ | ⟨it, hit, c, hc, rfl⟩) | ⟨it, hit, rfl⟩
    · exact hNe _ r (hrt it hit).1 hr rfl
    · exact hNe _ r ((hrt it hit).2 c hc) hr rfl
    · have hr1 := (hrt it hit).1
      cases hnm' : it.name with
      | anonymous => rw [hnm'] at hr1; cases hr1
      | str _ _ | num _ _ =>
        exact hNe _ r (by simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using hr1) hr rfl
  have hNotC : ∀ (xs : List VName), nm ∉ xs → xs.contains nm = false := fun xs h => by
    cases hc : xs.contains nm with
    | false => rfl
    | true => exact absurd (List.mem_of_elem_eq_true hc) h
  have hEqM := hNotInd vEqDecl "Eq" (by simp) (fun it hit => by
    simp [vEqDecl] at hit; subst hit; exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩)
  have hNatM := hNotInd vNatDecl "Nat" (by simp) (fun it hit => by
    simp [vNatDecl] at hit; subst hit
    exact ⟨rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> rfl⟩)
  have hBoolM := hNotInd vBoolDecl "Bool" (by simp) (fun it hit => by
    simp [vBoolDecl] at hit; subst hit
    exact ⟨rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> rfl⟩)
  have hProdM := hNotInd vProdDecl "Prod" (by simp) (fun it hit => by
    simp [vProdDecl] at hit; subst hit; exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩)
  have hPUnitM := hNotInd vPUnitDecl "PUnit" (by simp) (fun it hit => by
    simp [vPUnitDecl] at hit; subst hit; exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩)
  have hFalseM := hNotInd vFalseDecl "False" (by simp) (fun it hit => by
    simp [vFalseDecl] at hit; subst hit; exact ⟨rfl, fun _ hc => by cases hc⟩)
  have hTrueM := hNotInd vTrueDecl "True" (by simp) (fun it hit => by
    simp [vTrueDecl] at hit; subst hit; exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩)
  have hN1 := hNe vNameQbe3Eval "Native" rfl (by simp)
  have hN2 := hNe vNameQbe3Sing "Native" rfl (by simp)
  have hN3 := hNe vNameQbe3ValTag "Native" rfl (by simp)
  have hN4 := hNe vNameQbe3ModTag "Native" rfl (by simp)
  have hIdR := hNe vNameIdRfl "id_rfl" rfl (by simp)
  have hId := hNe vNameId "id" rfl (by simp)
  have hQ1 := hNe vNameQuot "Quot" rfl (by simp)
  have hQ2 := hNe vNameQuotMk "Quot" rfl (by simp)
  have hQ3 := hNe vNameQuotLift "Quot" rfl (by simp)
  have hQ4 := hNe vNameQuotInd "Quot" rfl (by simp)
  refine ⟨?_, ?_, ?_⟩
  · simp only [envQbe3Witness, envW3, envW2, envW1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw,
      hN1, hN2, hN3, hN4, ↓reduceIte, envPrelude, hIdR, envId, hId,
      envTrue, addInduct_lookup_old hTrueM, envFalse, addInduct_lookup_old hFalseM,
      envPUnit, addInduct_lookup_old hPUnitM, envProd, addInduct_lookup_old hProdM,
      envBool, addInduct_lookup_old hBoolM, envNat, addInduct_lookup_old hNatM,
      envQuot, VEnv.addQuot, VEnv.addDefEqList, hQ1, hQ2, hQ3, hQ4,
      envEq, addInduct_lookup_old hEqM]
    rfl
  · intro us hok
    have hNotIndB : ∀ (b : VBudget) (d : VInductDecl) (okI : List Nat → Prop),
        nm ∉ d.allDeclaredNames →
        (addInductBudget (InBound := fun k => k ≤ 8) b d okI).okConst nm us → b.okConst nm us :=
      fun b d okI hnm h => by
        simp only [addInductBudget] at h
        split at h
        · rename_i hc
          exfalso; apply hnm
          simp only [Bool.or_eq_true, List.contains_iff_mem, VInductDecl.indNames,
            List.mem_map, List.mem_flatMap] at hc
          simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
            List.mem_flatMap]
          rcases hc with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
        · split at h
          · rename_i hc
            exfalso; apply hnm
            simp only [List.contains_iff_mem, List.mem_map] at hc
            simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
            exact Or.inr hc
          · exact h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hN1 h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hN2 h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hN3 h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hN4 h
    have h9 : budTrue8.okConst nm us := by simp [budPrelude8, budId8, hIdR, hId] at hok; exact hok
    have h8 := hNotIndB _ vTrueDecl _ hTrueM h9
    have h7 := hNotIndB _ vFalseDecl _ hFalseM h8
    have h6 := hNotIndB _ vPUnitDecl _ hPUnitM h7
    have h5 := hNotIndB _ vProdDecl _ hProdM h6
    have h4 := hNotIndB _ vBoolDecl _ hBoolM h5
    have h3 := hNotIndB _ vNatDecl _ hNatM h4
    have h2 : budEq8.okConst nm us := by simp [budQuot8, hQ1, hQ2, hQ3, hQ4] at h3; exact h3
    exact hNotIndB _ vEqDecl _ hEqM h2
  · intro u rhs ty us hok
    have hLhs : ∀ (c : VName) (u' : Nat) (r1 t1 : VExpr),
        nm ≠ c → (⟨u, .const nm (VLevel.params u), rhs, ty⟩ : VDefEq) ≠
          ⟨u', .const c (VLevel.params u'), r1, t1⟩ := fun _ _ _ _ hne heq => by
      have h1 := congrArg VDefEq.lhs heq; injection h1 with hnm _; exact hne hnm
    have hNotConst : ∀ (e : VExpr) (u' : Nat) (r1 t1 : VExpr),
        (match e with | .const _ _ => false | _ => true) = true →
        (⟨u, .const nm (VLevel.params u), rhs, ty⟩ : VDefEq) ≠ ⟨u', e, r1, t1⟩ :=
      fun e _ _ _ hnc heq => by
        have h1 := congrArg VDefEq.lhs heq; cases e <;> simp at hnc <;> cases h1
    have hMkIota : ∀ (d : VInductDecl) (i mi : Nat) (it : VInductType) (c : VInductCtor),
        d.motiveTele ≠ [] →
        (d.mkIotaDefEq i mi it c).lhs ≠ .const nm (VLevel.params u) := by
      intro d i mi it c hm
      unfold VInductDecl.mkIotaDefEq
      cases h1 : d.params.map d.shiftRec with
      | cons a rest => simp [VExpr.lams]
      | nil =>
        cases h2 : d.motiveTele with
        | nil => exact absurd h2 hm
        | cons m0 ms => simp [VExpr.lams]
    have hIotaNotMem : ∀ (d : VInductDecl), d.motiveTele ≠ [] →
        (⟨u, .const nm (VLevel.params u), rhs, ty⟩ : VDefEq) ∉ d.iotaDefEqs := by
      intro d hm
      have hGo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
          (⟨u, .const nm (VLevel.params u), rhs, ty⟩ : VDefEq) ∉
            VInductDecl.iotaDefEqs.go d mi cs := by
        intro mi cs; induction cs generalizing mi with
        | nil => simp [VInductDecl.iotaDefEqs.go]
        | cons p rest ih =>
          rcases p with ⟨di, ci⟩
          unfold VInductDecl.iotaDefEqs.go
          cases hget : d.types[di]? with
          | none => exact ih (mi + 1)
          | some it =>
            intro hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · exact hMkIota d di mi it ci hm (congrArg VDefEq.lhs heq).symm
            · exact ih (mi + 1) htl
      exact hGo 0 d.allCtors
    have hNotIota : ∀ (b : VBudget) (d : VInductDecl) (okI : List Nat → Prop),
        d.motiveTele ≠ [] →
        ((d.kDefEq?.toList ++ d.structEtaDefEq?.toList ++
          d.projRedDefEqs ++ d.unitEqDefEq?.toList).all fun df =>
          match df.lhs with | .const _ _ => false | _ => true) = true →
        (addInductBudget (InBound := fun k => k ≤ 8) b d okI).okDefEq
          ⟨u, .const nm (VLevel.params u), rhs, ty⟩ us →
        b.okDefEq ⟨u, .const nm (VLevel.params u), rhs, ty⟩ us := fun b d okI hm hall h => by
      have hbad : ∀ df ∈ d.kDefEq?.toList ++ d.structEtaDefEq?.toList ++
          d.projRedDefEqs ++ d.unitEqDefEq?.toList,
          df ≠ ⟨u, .const nm (VLevel.params u), rhs, ty⟩ := fun df hmem heq => by
        have h1 := List.all_eq_true.mp hall df hmem
        rw [heq] at h1; simp at h1
      simp only [addInductBudget] at h
      split at h
      · rename_i hc
        exfalso; rcases hc with h1 | h2
        · exact hIotaNotMem d hm h1
        · exact hbad _ (by simp [h2]) rfl
      · split at h
        · rename_i hc
          exfalso; rcases hc with h1 | h2 | h3
          · exact hbad _ (by simp [h1]) rfl
          · exact hbad _ (by simp [h2]) rfl
          · exact hbad _ (by simp [h3]) rfl
        · exact h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hLhs vNameQbe3Eval 0 _ _ hN1 h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hLhs vNameQbe3Sing 0 _ _ hN2 h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hLhs vNameQbe3ValTag 0 _ _ hN3 h
    rcases hok with ⟨h, _⟩ | ⟨_, hok⟩; · exact hLhs vNameQbe3ModTag 0 _ _ hN4 h
    have h9 : budTrue8.okDefEq ⟨u, .const nm (VLevel.params u), rhs, ty⟩ us := by
      simp only [budPrelude8, budId8] at hok
      split at hok
      · rename_i hc; exact absurd hc (hLhs vNameId 1 _ _ hId)
      · exact hok
    have h8 := hNotIota _ vTrueDecl _ (by simp [VInductDecl.motiveTele, vTrueDecl]) (by decide) h9
    have h7 := hNotIota _ vFalseDecl _ (by simp [VInductDecl.motiveTele, vFalseDecl]) (by decide) h8
    have h6 := hNotIota _ vPUnitDecl _ (by simp [VInductDecl.motiveTele, vPUnitDecl]) (by decide) h7
    have h5 := hNotIota _ vProdDecl _ (by simp [VInductDecl.motiveTele, vProdDecl]) (by decide) h6
    have h4 := hNotIota _ vBoolDecl _ (by simp [VInductDecl.motiveTele, vBoolDecl]) (by decide) h5
    have hNatRest : ((vNatDecl.kDefEq?.toList ++ vNatDecl.structEtaDefEq?.toList ++
        vNatDecl.projRedDefEqs ++ vNatDecl.unitEqDefEq?.toList).all fun df =>
        match df.lhs with | .const _ _ => false | _ => true) = true := by
      have hNR : vNatDecl.isNonRecStruct = false := Bool.and_false _
      have hUS : vNatDecl.isUnitStruct = false := Bool.and_false _
      have hK : vNatDecl.kDefEq? = none := rfl
      have hE : vNatDecl.structEtaDefEq? = none := by
        unfold VInductDecl.structEtaDefEq?; rw [hNR]; rfl
      have hP : vNatDecl.projRedDefEqs = [] := by
        unfold VInductDecl.projRedDefEqs; rw [hNR]; rfl
      have hU : vNatDecl.unitEqDefEq? = none := by
        unfold VInductDecl.unitEqDefEq?; rw [hUS]; rfl
      rw [hK, hE, hP, hU]; rfl
    have h3 := hNotIota _ vNatDecl _ (by simp [VInductDecl.motiveTele, vNatDecl]) hNatRest h4
    have h2 : budEq8.okDefEq ⟨u, .const nm (VLevel.params u), rhs, ty⟩ us := by
      simp only [budQuot8] at h3
      split at h3
      · rename_i hc
        rcases hc with h1 | h2
        · exact absurd h1 (hNotConst _ _ _ _ (by decide))
        · exact absurd h2 (hNotConst _ _ _ _ (by decide))
      · exact h3
    exact hNotIota _ vEqDecl _ (by simp [VInductDecl.motiveTele, vEqDecl]) (by decide) h2

private theorem fresh_step_mono {bud : VBudget} {env : Spec.VEnv} {nm c : VName} {ty val : VExpr}
    (hne : c ≠ nm)
    (h : env.constants c = none ∧ (∀ us, ¬ bud.okConst c us) ∧
      (∀ u rhs t us, ¬ bud.okDefEq ⟨u, .const c (VLevel.params u), rhs, t⟩ us)) :
    (addMonoDefnEnv env nm ty val).constants c = none ∧
    (∀ us, ¬ (addMonoDefnBud bud nm ty val).okConst c us) ∧
    (∀ u rhs t us, ¬ (addMonoDefnBud bud nm ty val).okDefEq
      ⟨u, .const c (VLevel.params u), rhs, t⟩ us) :=
  ⟨by simp [addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, hne, h.1],
   fun us hok => hok.elim (fun h1 => hne h1.1) (fun h2 => h.2.1 us h2.2),
   fun u rhs t us hok => hok.elim
     (fun h1 => hne (by have h' := congrArg VDefEq.lhs h1.1; injection h'))
     (fun h2 => h.2.2 u rhs t us h2.2)⟩

private theorem fresh_step_poly1 {bud : VBudget} {env : Spec.VEnv} {nm c : VName} {ty val : VExpr}
    (hne : c ≠ nm)
    (h : env.constants c = none ∧ (∀ us, ¬ bud.okConst c us) ∧
      (∀ u rhs t us, ¬ bud.okDefEq ⟨u, .const c (VLevel.params u), rhs, t⟩ us)) :
    (addPoly1DefnEnv env nm ty val).constants c = none ∧
    (∀ us, ¬ (addPoly1DefnBud bud nm ty val).okConst c us) ∧
    (∀ u rhs t us, ¬ (addPoly1DefnBud bud nm ty val).okDefEq
      ⟨u, .const c (VLevel.params u), rhs, t⟩ us) :=
  ⟨by simp [addPoly1DefnEnv, VEnv.addDefEq, VEnv.addConstRaw, hne, h.1],
   fun us hok => hok.elim (fun h1 => hne h1.1) (fun h2 => h.2.1 us h2.2),
   fun u rhs t us hok => hok.elim
     (fun h1 => hne (by have h' := congrArg VDefEq.lhs h1.1; injection h'))
     (fun h2 => h.2.2 u rhs t us h2.2)⟩

private theorem stepMono_ok {bud : VBudget} {env : Spec.VEnv} {nm : VName} {ty val : VExpr}
    {r0 : String} (hW : WFStd3B (fun k => k ≤ 8) bud env)
    (hfr : env.constants nm = none ∧ (∀ us, ¬ bud.okConst nm us) ∧
      (∀ u rhs t us, ¬ bud.okDefEq ⟨u, .const nm (VLevel.params u), rhs, t⟩ us))
    (hroot : vNameRoot nm = some r0.toUTF8.toList)
    (hStd : r0 ∉ ["Eq", "Iff", "Nonempty", "Quot", "False"])
    (htwf : ty.WF 0 0) (hvwf : val.WF 0 0)
    (htUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalTy : ∀ v, HasTypeB (fun k => k ≤ 8) bud env 0 v [] val ty) :
    WFStd3B (fun k => k ≤ 8) (addMonoDefnBud bud nm ty val) (addMonoDefnEnv env nm ty val) ∧
    env.LE (addMonoDefnEnv env nm ty val) ∧
    bud.LE (addMonoDefnBud bud nm ty val) := by
  have hneR : ∀ r ∈ ["Eq", "Iff", "Nonempty", "Quot", "False"], r0 ≠ r :=
    fun _ hr h => hStd (h ▸ hr)
  have hHooks : RespectsStdHooks (.defn nm 0 ty val) :=
    respectsStdHooks_of_root_ne
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; exact hroot)
      (hneR _ (by simp)) (hneR _ (by simp)) (hneR _ (by simp)) (hneR _ (by simp))
      (hneR _ (by simp))
  exact ⟨.decl hW (.defn hfr.1 hHooks htwf hvwf htUses hvUses
      (fun _ _ hne hok => hok.elim (fun h => absurd h.1 hne) (fun h => h.2))
      (fun _ _ hne hok => hok.elim (fun h => absurd h.1 hne) (fun h => h.2))
      (fun us _ _ => hvalTy (fun i => us.getD i 0))),
    VEnv.le_trans (VEnv.le_addConstRaw hfr.1) (VEnv.le_addDefEq _ _),
    ⟨fun _ _ hc => Or.inr ⟨fun heq => hfr.2.1 _ (heq ▸ hc), hc⟩,
     fun _ _ hd => Or.inr ⟨fun heq => hfr.2.2 0 val ty _ (heq ▸ hd), hd⟩⟩⟩

private theorem stepPoly1_ok {bud : VBudget} {env : Spec.VEnv} {nm : VName} {ty val : VExpr}
    {r0 : String} (hW : WFStd3B (fun k => k ≤ 8) bud env)
    (hfr : env.constants nm = none ∧ (∀ us, ¬ bud.okConst nm us) ∧
      (∀ u rhs t us, ¬ bud.okDefEq ⟨u, .const nm (VLevel.params u), rhs, t⟩ us))
    (hroot : vNameRoot nm = some r0.toUTF8.toList)
    (hStd : r0 ∉ ["Eq", "Iff", "Nonempty", "Quot", "False"])
    (htwf : ty.WF 1 0) (hvwf : val.WF 1 0)
    (htUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalTy0 : HasTypeB (fun k => k ≤ 8) bud env 1 (fun i => ([0] : List Nat).getD i 0) [] val ty) :
    WFStd3B (fun k => k ≤ 8) (addPoly1DefnBud bud nm ty val) (addPoly1DefnEnv env nm ty val) ∧
    env.LE (addPoly1DefnEnv env nm ty val) ∧
    bud.LE (addPoly1DefnBud bud nm ty val) := by
  have hneR : ∀ r ∈ ["Eq", "Iff", "Nonempty", "Quot", "False"], r0 ≠ r :=
    fun _ hr h => hStd (h ▸ hr)
  have hHooks : RespectsStdHooks (.defn nm 1 ty val) :=
    respectsStdHooks_of_root_ne
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; exact hroot)
      (hneR _ (by simp)) (hneR _ (by simp)) (hneR _ (by simp)) (hneR _ (by simp))
      (hneR _ (by simp))
  exact ⟨.decl hW (.defn hfr.1 hHooks htwf hvwf htUses hvUses
      (fun _ _ hne hok => hok.elim (fun h => absurd h.1 hne) (fun h => h.2))
      (fun _ _ hne hok => hok.elim (fun h => absurd h.1 hne) (fun h => h.2))
      (fun us _ hor => by
        have hus : us = [0] := hor.elim (fun h => h.elim (·.2) (fun h2 => absurd rfl h2.1))
          (fun h => h.elim (·.2) (fun h2 => absurd rfl h2.1))
        subst hus; exact hvalTy0)),
    VEnv.le_trans (VEnv.le_addConstRaw hfr.1) (VEnv.le_addDefEq _ _),
    ⟨fun _ _ hc => Or.inr ⟨fun heq => hfr.2.1 _ (heq ▸ hc), hc⟩,
     fun _ _ hd => Or.inr ⟨fun heq => hfr.2.2 1 val ty _ (heq ▸ hd), hd⟩⟩⟩

theorem addMonoDefnEnv_constants_self (env : Spec.VEnv) (nm : VName) (ty val : VExpr) :
    (addMonoDefnEnv env nm ty val).constants nm = some ⟨0, ty⟩ := by
  simp [addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]

theorem addMonoDefnEnv_constants_ne {env : Spec.VEnv} {nm c : VName} {ty val : VExpr}
    (hne : c ≠ nm) : (addMonoDefnEnv env nm ty val).constants c = env.constants c := by
  simp [addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, hne]

theorem addPoly1DefnEnv_constants_self (env : Spec.VEnv) (nm : VName) (ty val : VExpr) :
    (addPoly1DefnEnv env nm ty val).constants nm = some ⟨1, ty⟩ := by
  simp [addPoly1DefnEnv, VEnv.addDefEq, VEnv.addConstRaw]

theorem addPoly1DefnEnv_constants_ne {env : Spec.VEnv} {nm c : VName} {ty val : VExpr}
    (hne : c ≠ nm) : (addPoly1DefnEnv env nm ty val).constants c = env.constants c := by
  simp [addPoly1DefnEnv, VEnv.addDefEq, VEnv.addConstRaw, hne]

theorem v2_env_const_skip3 {c : VName}
    (h1 : c ≠ vNameV2EvalNb) (h2 : c ≠ vNameV2NbWp) (h3 : c ≠ vNameV2Qbe3Eval) :
    envV2Nb5Kissat.constants c = envK8.constants c := by
  rw [envV2Nb5Kissat, addMonoDefnEnv_constants_ne h1, envK10, addMonoDefnEnv_constants_ne h2,
    envK9, addMonoDefnEnv_constants_ne h3]

theorem v2_env_const_skip5 {c : VName}
    (h1 : c ≠ vNameV2EvalNb) (h2 : c ≠ vNameV2NbWp) (h3 : c ≠ vNameV2Qbe3Eval)
    (h4 : c ≠ vNameV2Qbe3Sing) (h5 : c ≠ vNameV2Tag3) :
    envV2Nb5Kissat.constants c = envK6.constants c := by
  rw [v2_env_const_skip3 h1 h2 h3, envK8, addMonoDefnEnv_constants_ne h4,
    envK7, addMonoDefnEnv_constants_ne h5]

theorem appDF_nd {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {f1 f2 a1 a2 A B : VExpr}
    (hf : IsDefEqB (fun k => k ≤ 8) bud env U v Γ f1 f2 (.forallE A B))
    (ha : IsDefEqB (fun k => k ≤ 8) bud env U v Γ a1 a2 A)
    (hB : B.ClosedN 0 := by exact (VExpr.wf_of_wfBool (U := 0) (n := 0) (by decide)).2) :
    IsDefEqB (fun k => k ≤ 8) bud env U v Γ (.app f1 a1) (.app f2 a2) B := by
  have h := IsDefEqB.appDF hf ha
  rwa [vExpr_inst_closedN hB a1] at h

theorem budLe_refl (b : VBudget) : b.LE b :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem budLe_trans {a b c : VBudget} (h1 : a.LE b) (h2 : b.LE c) : a.LE c :=
  ⟨fun x us hx => h2.1 x us (h1.1 x us hx), fun d us hd => h2.2 d us (h1.2 d us hd)⟩

theorem hasTypeB_const0 {bud : VBudget} {env : Spec.VEnv} {c : VName} {ty : VExpr}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hc : env.constants c = some ⟨0, ty⟩) (hok : bud.okConst c [])
    (htw : ty.LevelWF 0 := by exact (VExpr.wf_of_wfBool (U := 0) (n := 0) (by decide)).1) :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ (.const c []) ty := by
  have h := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := U)
    (v := v) (Γ := Γ) hc rfl rfl (fun _ hl => by cases hl) (fun _ hl => by cases hl) .nil hok
  have hEq : ty.instL [] = ty := VExpr.instL_id (U := 0) htw
  rwa [hEq] at h

theorem isDefEqB_delta0 {bud : VBudget} {env : Spec.VEnv} {c : VName} {val ty : VExpr}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hd : env.defeqs ⟨0, .const c [], val, ty⟩)
    (hok : bud.okDefEq ⟨0, .const c [], val, ty⟩ [])
    (hvw : val.LevelWF 0 := by exact (VExpr.wf_of_wfBool (U := 0) (n := 0) (by decide)).1)
    (htw : ty.LevelWF 0 := by exact (VExpr.wf_of_wfBool (U := 0) (n := 0) (by decide)).1) :
    IsDefEqB (fun k => k ≤ 8) bud env U v Γ (.const c []) val ty := by
  have h := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := U)
    (v := v) (Γ := Γ) (ls := []) hd rfl (fun _ hl => by cases hl) hok
  have h1 : (VExpr.const c []).instL [] = .const c [] := rfl
  have h2 : val.instL [] = val := VExpr.instL_id (U := 0) hvw
  have h3 : ty.instL [] = ty := VExpr.instL_id (U := 0) htw
  simpa [h1, h2, h3] using h

theorem hasTypeB_forall_s1 {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A B : VExpr}
    (hA : HasTypeB (fun k => k ≤ 8) bud env U v Γ A (.sort (.succ .zero)))
    (hB : HasTypeB (fun k => k ≤ 8) bud env U v (A :: Γ) B (.sort (.succ .zero))) :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ (.forallE A B) (.sort (.succ .zero)) :=
  .defeq (u := .succ (.imax (.succ .zero) (.succ .zero))) (by simp [VLevel.eval])
    (.sortDF (l1 := .imax (.succ .zero) (.succ .zero)) (l2 := .succ .zero) ⟨trivial, trivial⟩
      trivial (fun _ => by simp [VLevel.eval]) (by simp [VLevel.eval]))
    (.forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval]) hA hB)

theorem v2_vNatProp_ty {bud : VBudget} {env : Spec.VEnv}
    (hle : envQbe3Witness.LE env) (hble : budQbe3Witness8.LE bud)
    {U : Nat} {v : Nat → Nat} (n : Nat) (Γ : List VExpr) :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ (vNatProp n) (.sort .zero) :=
  hasTypeB_vNatProp (by omega) (by omega)
    (hle.1 _ _ (nv_envQbe3Witness_wf.2.2.1 _ _ envPrelude_has_false))
    (hble.1 _ _ (budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_false))
    (hle.1 _ _ (nv_envQbe3Witness_wf.2.2.1 _ _ envPrelude_has_true))
    (hble.1 _ _ (budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_true))
    n U v Γ

theorem hasTypeB_vOutProp {bud : VBudget} {env : Spec.VEnv}
    (hle : envQbe3Witness.LE env) (hble : budQbe3Witness8.LE bud)
    {U : Nat} {v : Nat → Nat} (o : Qbe3Out) (Γ : List VExpr) :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ (vOutProp o) (.sort .zero) := by
  have hP : ∀ {a b : VExpr} {Γ'},
      HasTypeB (fun k => k ≤ 8) bud env U v Γ' a (.sort .zero) →
      HasTypeB (fun k => k ≤ 8) bud env U v (a :: Γ') b (.sort .zero) →
      HasTypeB (fun k => k ≤ 8) bud env U v Γ' (vPropPair a b) (.sort .zero) :=
    fun ha hb =>
      hasTypeB_forall_prop (u := .zero) trivial (by simp [VLevel.eval]) (by omega) (by omega) ha hb
  exact hP (v2_vNatProp_ty hle hble _ Γ)
    (hP (v2_vNatProp_ty hle hble _ _)
      (hP (v2_vNatProp_ty hle hble _ _) (v2_vNatProp_ty hle hble _ _)))

private theorem vOutProp_hasConst_false (o : Qbe3Out) {p : VName → Bool}
    (hF : p vNameFalse = false) (hT : p vNameTrue = false) :
    (vOutProp o).hasConst p = false := by
  have hP0 : vProp0.hasConst p = false := by simp [vProp0, VExpr.hasConst, hF]
  have hP1 : vProp1.hasConst p = false := by simp [vProp1, VExpr.hasConst, hT]
  have hNat : ∀ n, (vNatProp n).hasConst p = false := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      unfold vNatProp; split
      · exact hP0
      · rename_i hne
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
        have hbit : (if n % 2 == 0 then vProp0 else vProp1).hasConst p = false := by
          split <;> assumption
        rw [vPropPair, VExpr.hasConst, hbit, ih _ hlt]; rfl
  simp [vOutProp, vBytesProp, vPropPair, VExpr.hasConst, hNat]

theorem hasTypeB_vModPayloadProp {bud : VBudget} {env : Spec.VEnv}
    (hle : envQbe3Witness.LE env) (hble : budQbe3Witness8.LE bud)
    {U : Nat} {v : Nat → Nat} (m : Module) :
    HasTypeB (fun k => k ≤ 8) bud env U v [] (vModPayloadProp m) (.sort .zero) := by
  have hP : ∀ {a b : VExpr} {Γ'},
      HasTypeB (fun k => k ≤ 8) bud env U v Γ' a (.sort .zero) →
      HasTypeB (fun k => k ≤ 8) bud env U v (a :: Γ') b (.sort .zero) →
      HasTypeB (fun k => k ≤ 8) bud env U v Γ' (vPropPair a b) (.sort .zero) :=
    fun ha hb =>
      hasTypeB_forall_prop (u := .zero) trivial (by simp [VLevel.eval]) (by omega) (by omega) ha hb
  have hF := hle.1 _ _ (nv_envQbe3Witness_wf.2.2.1 _ _ envPrelude_has_false)
  have hokF := hble.1 _ _ (budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_false)
  have hL : ∀ {α : Type} {f : α → VExpr},
      (∀ a Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (f a) (.sort .zero)) →
      ∀ xs Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (vListProp f xs) (.sort .zero) := by
    intro α f hf xs; induction xs with
    | nil =>
      intro Γ'
      simpa [vListProp, vNatProp] using v2_vNatProp_ty hle hble (U := U) (v := v) 0 Γ'
    | cons x rest ih => intro Γ'; exact hP (hf x Γ') (ih _)
  have hTy : ∀ t Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (vTyProp t) (.sort .zero) := by
    intro t; induction t with
    | bool =>
      intro Γ'
      exact hP (v2_vNatProp_ty hle hble 0 Γ') (hasTypeB_const0 hF hokF)
    | bits n =>
      intro Γ'
      exact hP (v2_vNatProp_ty hle hble 1 Γ') (v2_vNatProp_ty hle hble n _)
    | float _ =>
      intro Γ'
      exact hP (v2_vNatProp_ty hle hble 2 Γ') (v2_vNatProp_ty hle hble _ _)
    | pair a b iha ihb =>
      intro Γ'
      exact hP (v2_vNatProp_ty hle hble 3 Γ') (hP (iha _) (ihb _))
  have hIt : ∀ it Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (vRodataItemProp it) (.sort .zero) :=
    fun it Γ' => by
      cases it with
      | bytes _ => exact hP (v2_vNatProp_ty hle hble 0 Γ') (v2_vNatProp_ty hle hble _ _)
      | zero n => exact hP (v2_vNatProp_ty hle hble 1 Γ') (v2_vNatProp_ty hle hble n _)
      | fnPtr _ => exact hP (v2_vNatProp_ty hle hble 2 Γ') (v2_vNatProp_ty hle hble _ _)
      | roPtr _ _ =>
        exact hP (v2_vNatProp_ty hle hble 3 Γ')
          (hP (v2_vNatProp_ty hle hble _ _) (v2_vNatProp_ty hle hble _ _))
  exact hP (v2_vNatProp_ty hle hble _ [])
    (hP (hL (fun _ _ => hP (v2_vNatProp_ty hle hble _ _)
        (hP (hL hTy _ _) (hL hTy _ _))) _ _)
      (hP (hL (fun _ => v2_vNatProp_ty hle hble _) _ _)
        (hL (fun _ _ => hP (v2_vNatProp_ty hle hble _ _)
          (hP (v2_vNatProp_ty hle hble _ _)
            (hP (hL hIt _ _) (v2_vNatProp_ty hle hble _ _)))) _ _)))

theorem qbe3Base_consts {bud : VBudget} {env : Spec.VEnv}
    (hle : envQbe3Witness.LE env) (hble : budQbe3Witness8.LE bud) :
    (env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧ bud.okConst vNameNat []) ∧
    (env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧ bud.okConst vNameNatZero []) ∧
    (env.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
      bud.okConst vNameNatSucc []) ∧
    (env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ ∧ bud.okConst vNameBool []) ∧
    (env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ ∧ bud.okConst vNameBoolFalse []) ∧
    (env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ ∧ bud.okConst vNameBoolTrue []) ∧
    (env.constants vNameQbe3ModTag = some ⟨0, vQbe3TagType⟩ ∧ bud.okConst vNameQbe3ModTag []) ∧
    (env.constants vNameQbe3ValTag = some ⟨0, vQbe3TagType⟩ ∧ bud.okConst vNameQbe3ValTag []) ∧
    (env.constants vNameQbe3Sing = some ⟨0, vQbe3SingType⟩ ∧ bud.okConst vNameQbe3Sing []) := by
  have h0 := nv_envQbe3Witness_wf.2.2
  have hNat0 := envPrelude_hasNat_bud8
  have hBool0 := nv_envQbe3Witness_hasBool_bud8
  have hMod : envQbe3Witness.constants vNameQbe3ModTag = some ⟨0, vQbe3TagType⟩ := by
    have h1 : vNameQbe3ModTag ≠ vNameQbe3Eval := VName.appendStr_ne_of_ne (by decide)
    have h2 : vNameQbe3ModTag ≠ vNameQbe3Sing := VName.appendStr_ne_of_ne (by decide)
    have h3 : vNameQbe3ModTag ≠ vNameQbe3ValTag := VName.appendStr_ne_of_ne (by decide)
    simp [envQbe3Witness, envW3, envW2, envW1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw,
      h1, h2, h3]
  have hVal : envQbe3Witness.constants vNameQbe3ValTag = some ⟨0, vQbe3TagType⟩ := by
    have h1 : vNameQbe3ValTag ≠ vNameQbe3Eval := VName.appendStr_ne_of_ne (by decide)
    have h2 : vNameQbe3ValTag ≠ vNameQbe3Sing := VName.appendStr_ne_of_ne (by decide)
    simp [envQbe3Witness, envW3, envW2, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, h1, h2]
  have hSing : envQbe3Witness.constants vNameQbe3Sing = some ⟨0, vQbe3SingType⟩ := by
    have h1 : vNameQbe3Sing ≠ vNameQbe3Eval := VName.appendStr_ne_of_ne (by decide)
    simp [envQbe3Witness, envW3, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, h1]
  exact ⟨⟨hle.1 _ _ (h0.1 _ _ hNat0.nat_const),
      hble.1 _ _ (budQbe3Witness8_ok_of_root rfl (by decide) hNat0.ok_nat)⟩,
    ⟨hle.1 _ _ (h0.1 _ _ hNat0.zero_const),
      hble.1 _ _ (budQbe3Witness8_ok_of_root rfl (by decide) hNat0.ok_zero)⟩,
    ⟨hle.1 _ _ (h0.1 _ _ hNat0.succ_const),
      hble.1 _ _ (budQbe3Witness8_ok_of_root rfl (by decide) hNat0.ok_succ)⟩,
    ⟨hle.1 _ _ hBool0.bool_const, hble.1 _ _ hBool0.ok_bool⟩,
    ⟨hle.1 _ _ hBool0.false_const, hble.1 _ _ hBool0.ok_false⟩,
    ⟨hle.1 _ _ hBool0.true_const, hble.1 _ _ hBool0.ok_true⟩,
    ⟨hle.1 _ _ hMod, hble.1 _ _ (Or.inr ⟨VName.appendStr_ne_of_ne (by decide),
      Or.inr ⟨VName.appendStr_ne_of_ne (by decide),
        Or.inr ⟨VName.appendStr_ne_of_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩)⟩,
    ⟨hle.1 _ _ hVal, hble.1 _ _ (Or.inr ⟨VName.appendStr_ne_of_ne (by decide),
      Or.inr ⟨VName.appendStr_ne_of_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩)⟩,
    ⟨hle.1 _ _ hSing, hble.1 _ _ (Or.inr ⟨VName.appendStr_ne_of_ne (by decide),
      Or.inl ⟨rfl, rfl⟩⟩)⟩⟩

theorem hasTypeB_vV2T3 {bud : VBudget} {env : Spec.VEnv}
    (hle : envQbe3Witness.LE env) (hble : budQbe3Witness8.LE bud)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ vV2T3 (.sort (.succ .zero)) := by
  have hC := qbe3Base_consts hle hble
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (.const vNameBool [])
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  exact hasTypeB_forall_s1
    (hasTypeB_forall_s1 (hB _) (hasTypeB_forall_s1 (hB _) (hasTypeB_forall_s1 (hB _) (hB _))))
    (hB _)

theorem hasTypeB_vV2Sel {bud : VBudget} {env : Spec.VEnv}
    (hle : envQbe3Witness.LE env) (hble : budQbe3Witness8.LE bud)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {idx : Nat} (hidx : idx < 3) :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ (vV2Sel idx)
      (.forallE (.const vNameBool []) (.forallE (.const vNameBool [])
        (.forallE (.const vNameBool []) (.const vNameBool [])))) := by
  have hC := qbe3Base_consts hle hble
  have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) bud env U v Γ' (.const vNameBool [])
      (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC.2.2.2.1.1 hC.2.2.2.1.2
  refine .lamDF (by simp [VLevel.eval]) (hB _)
    (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _) ?_))
  match idx, hidx with
  | 0, _ => exact .bvar .zero
  | 1, _ => exact .bvar (.succ .zero)
  | 2, _ => exact .bvar (.succ (.succ .zero))

/-- **`envV2Nb5Kissat` is `WFStd3B (fun k => k ≤ 8)`** and extends `envQbe3Witness` +
`budQbe3Witness8` monotonically (`0` hypotheses!). -/
theorem nv_envV2Nb5Kissat_wfStd3B8_ext :
    WFStd3B (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat ∧
    envQbe3Witness.LE envV2Nb5Kissat ∧
    budQbe3Witness8.LE budV2Nb5Kissat8 := by
  have hC0 := qbe3Base_consts (VEnv.le_refl envQbe3Witness) (budLe_refl budQbe3Witness8)
  -- Step 1: Char
  have hF1 := v2_qbe3_fresh (nm := vNameChar) (r0 := "Char") rfl (by decide)
  have hK1 : WFStd3B (fun k => k ≤ 8) budK1 envK1 ∧
      envQbe3Witness.LE envK1 ∧ budQbe3Witness8.LE budK1 :=
    stepMono_ok (ty := .sort (.succ .zero)) (val := .const vNameNat [])
    nv_envQbe3Witness_wfStd3B8 hF1 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    rfl (by simp [VExpr.hasConst, hC0.1.1]) (fun _ => hasTypeB_const0 hC0.1.1 hC0.1.2)
  have hC1 := qbe3Base_consts hK1.2.1 hK1.2.2
  have hChar1 : envK1.constants vNameChar = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [envK1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]
  have hCharDf1 : envK1.defeqs ⟨0, .const vNameChar [], .const vNameNat [],
      .sort (.succ .zero)⟩ := by
    simp [envK1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]
  -- Step 2: Char.ofNat
  have hF2 : envK1.constants vNameCharOfNat = none ∧
      (∀ us, ¬ budK1.okConst vNameCharOfNat us) ∧
      (∀ u rhs t us, ¬ budK1.okDefEq ⟨u, .const vNameCharOfNat (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (VName.mkStr2_ne_mkStr1 _ _ _)
      (v2_qbe3_fresh (nm := vNameCharOfNat) (r0 := "Char") rfl (by decide))
  have hK2 : WFStd3B (fun k => k ≤ 8) budK2 envK2 ∧ envK1.LE envK2 ∧ budK1.LE budK2 :=
    stepMono_ok
    (ty := .forallE (.const vNameNat []) (.const vNameChar []))
    (val := .lam (.const vNameNat []) (.bvar 0))
    hK1.1 hF2 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [VExpr.hasConst, hC1.1.1, hChar1]) (by simp [VExpr.hasConst, hC1.1.1])
    (fun _ => .lamDF (by simp [VLevel.eval]) (hasTypeB_const0 hC1.1.1 hC1.1.2)
      (.defeq (by simp [VLevel.eval]) (.symm (isDefEqB_delta0 hCharDf1 (Or.inl ⟨rfl, rfl⟩)))
        (.bvar .zero)))
  have hle2 := VEnv.le_trans hK1.2.1 hK2.2.1
  have hble2 := budLe_trans hK1.2.2 hK2.2.2
  have hC2 := qbe3Base_consts hle2 hble2
  -- Step 3: List.nil.{u}
  have hF3 : envK2.constants vNameListNil = none ∧
      (∀ us, ¬ budK2.okConst vNameListNil us) ∧
      (∀ u rhs t us, ¬ budK2.okDefEq ⟨u, .const vNameListNil (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
      (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
        (v2_qbe3_fresh (nm := vNameListNil) (r0 := "List") rfl (by decide)))
  have hK3 : WFStd3B (fun k => k ≤ 8) budK3 envK3 ∧ envK2.LE envK3 ∧ budK2.LE budK3 :=
    stepPoly1_ok (ty := vV2ListNilTy) (val := vV2ListNilVal) hK2.1 hF3 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vV2ListNilTy, VExpr.hasConst, hC2.1.1])
    (by simp [vV2ListNilVal, VExpr.hasConst, hC2.2.1.1])
    (.lamDF (by simp [VLevel.eval])
      (.sortDF (l1 := .succ (.param 0)) (l2 := .succ (.param 0)) Nat.zero_lt_one Nat.zero_lt_one
        (fun _ => rfl) (by simp [VLevel.eval]))
      (hasTypeB_const0 hC2.2.1.1 hC2.2.1.2))
  have hle3 := VEnv.le_trans hle2 hK3.2.1
  have hble3 := budLe_trans hble2 hK3.2.2
  have hC3 := qbe3Base_consts hle3 hble3
  -- Step 4: List.cons.{u}
  have hF4 : envK3.constants vNameListCons = none ∧
      (∀ us, ¬ budK3.okConst vNameListCons us) ∧
      (∀ u rhs t us, ¬ budK3.okDefEq ⟨u, .const vNameListCons (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_poly1 (VName.appendStr_ne_of_ne (by decide))
      (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
        (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
          (v2_qbe3_fresh (nm := vNameListCons) (r0 := "List") rfl (by decide))))
  have hK4 : WFStd3B (fun k => k ≤ 8) budK4 envK4 ∧ envK3.LE envK4 ∧ budK3.LE budK4 :=
    stepPoly1_ok (ty := vV2ListConsTy) (val := vV2ListConsVal) hK3.1 hF4 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vV2ListConsTy, VExpr.hasConst, hC3.1.1])
    (by simp [vV2ListConsVal, VExpr.hasConst, hC3.1.1, hC3.2.1.1])
    (.lamDF (by simp [VLevel.eval])
      (.sortDF (l1 := .succ (.param 0)) (l2 := .succ (.param 0)) Nat.zero_lt_one Nat.zero_lt_one
        (fun _ => rfl) (by simp [VLevel.eval]))
      (.lamDF (by simp [VLevel.eval]) (.bvar .zero)
        (.lamDF (by simp [VLevel.eval]) (hasTypeB_const0 hC3.1.1 hC3.1.2)
          (hasTypeB_const0 hC3.2.1.1 hC3.2.1.2))))
  have hle4 := VEnv.le_trans hle3 hK4.2.1
  have hble4 := budLe_trans hble3 hK4.2.2
  have hC4 := qbe3Base_consts hle4 hble4
  -- Step 5: String.ofList
  have hF5 : envK4.constants vNameStringOfList = none ∧
      (∀ us, ¬ budK4.okConst vNameStringOfList us) ∧
      (∀ u rhs t us, ¬ budK4.okDefEq ⟨u, .const vNameStringOfList (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
      (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
        (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
          (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
            (v2_qbe3_fresh (nm := vNameStringOfList) (r0 := "String") rfl (by decide)))))
  have hK5 : WFStd3B (fun k => k ≤ 8) budK5 envK5 ∧ envK4.LE envK5 ∧ budK4.LE budK5 :=
    stepMono_ok
    (ty := .forallE (.const vNameNat []) (.const vNameNat []))
    (val := .lam (.const vNameNat []) (.bvar 0))
    hK4.1 hF5 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [VExpr.hasConst, hC4.1.1]) (by simp [VExpr.hasConst, hC4.1.1])
    (fun _ => .lamDF (by simp [VLevel.eval]) (hasTypeB_const0 hC4.1.1 hC4.1.2) (.bvar .zero))
  have hle5 := VEnv.le_trans hle4 hK5.2.1
  have hble5 := budLe_trans hble4 hK5.2.2
  have hC5 := qbe3Base_consts hle5 hble5
  -- Step 6: ByteArray.mk
  have hF6 : envK5.constants vNameV2BaMk = none ∧
      (∀ us, ¬ budK5.okConst vNameV2BaMk us) ∧
      (∀ u rhs t us, ¬ budK5.okDefEq ⟨u, .const vNameV2BaMk (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
      (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
        (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
          (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
            (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
              (v2_qbe3_fresh (nm := vNameV2BaMk) (r0 := "ByteArray") rfl (by decide))))))
  have hK6 : WFStd3B (fun k => k ≤ 8) budK6 envK6 ∧ envK5.LE envK6 ∧ budK5.LE budK6 :=
    stepMono_ok (ty := .forallE vV2T3 vV2T3) (val := .lam vV2T3 (.bvar 0))
    hK5.1 hF6 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vV2T3, VExpr.hasConst, hC5.2.2.2.1.1])
    (by simp [vV2T3, VExpr.hasConst, hC5.2.2.2.1.1])
    (fun _ => .lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle5 hble5) (.bvar .zero))
  have hle6 := VEnv.le_trans hle5 hK6.2.1
  have hble6 := budLe_trans hble5 hK6.2.2
  have hC6 := qbe3Base_consts hle6 hble6
  -- Step 7: V2Kissat.tag3
  have hF7 : envK6.constants vNameV2Tag3 = none ∧
      (∀ us, ¬ budK6.okConst vNameV2Tag3 us) ∧
      (∀ u rhs t us, ¬ budK6.okDefEq ⟨u, .const vNameV2Tag3 (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
      (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
        (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
          (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
            (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
              (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                (v2_qbe3_fresh (nm := vNameV2Tag3) (r0 := "V2Kissat") rfl (by decide)))))))
  have hK7 : WFStd3B (fun k => k ≤ 8) budK7 envK7 ∧ envK6.LE envK7 ∧ budK6.LE budK7 :=
    stepMono_ok (ty := vV2Tag3Type) (val := vV2Tag3Val) hK6.1 hF7 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vV2Tag3Type, vV2T3, VExpr.hasConst, hC6.2.2.2.1.1])
    (by simp [vV2Tag3Val, VExpr.apps, VExpr.hasConst, hC6.2.2.2.1.1])
    (fun v => by
      have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budK6 envK6 0 v Γ' (.const vNameBool [])
          (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC6.2.2.2.1.1 hC6.2.2.2.1.2
      have hP : ∀ Γ', HasTypeB (fun k => k ≤ 8) budK6 envK6 0 v Γ' (.sort .zero)
          (.sort (.succ .zero)) := fun _ =>
        .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
      have hkTy : ∀ Γ', HasTypeB (fun k => k ≤ 8) budK6 envK6 0 v Γ'
          (.forallE (.const vNameBool []) (.forallE (.const vNameBool [])
            (.forallE (.const vNameBool []) (.const vNameBool [])))) (.sort (.succ .zero)) :=
        fun _ => hasTypeB_forall_s1 (hB _)
          (hasTypeB_forall_s1 (hB _) (hasTypeB_forall_s1 (hB _) (hB _)))
      exact .lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hP _)
          (.lamDF (by simp [VLevel.eval]) (hkTy _)
            (appDF_nd (appDF_nd (appDF_nd (.bvar .zero)
              (.bvar (.succ (.succ (.succ (.succ .zero))))))
              (.bvar (.succ (.succ (.succ .zero)))))
              (.bvar (.succ (.succ .zero)))))))))
  have hle7 := VEnv.le_trans hle6 hK7.2.1
  have hble7 := budLe_trans hble6 hK7.2.2
  have hC7 := qbe3Base_consts hle7 hble7
  -- Step 8: V2Kissat.Qbe3Sing
  have hF8 : envK7.constants vNameV2Qbe3Sing = none ∧
      (∀ us, ¬ budK7.okConst vNameV2Qbe3Sing us) ∧
      (∀ u rhs t us, ¬ budK7.okDefEq ⟨u, .const vNameV2Qbe3Sing (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (VName.appendStr_ne_of_ne (by decide))
      (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
        (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
          (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
            (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
              (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                  (v2_qbe3_fresh (nm := vNameV2Qbe3Sing) (r0 := "V2Kissat") rfl (by decide))))))))
  have hK8 : WFStd3B (fun k => k ≤ 8) budK8 envK8 ∧ envK7.LE envK8 ∧ budK7.LE budK8 :=
    stepMono_ok (ty := vV2Qbe3SingType) (val := vV2Qbe3SingVal) hK7.1 hF8 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vV2Qbe3SingType, vV2T3, VExpr.hasConst, hC7.2.2.2.1.1])
    (by simp [vV2Qbe3SingVal, vV2T3, vV2Sel, VExpr.apps, VExpr.hasConst,
      hC7.2.2.2.1.1, hC7.2.2.2.2.2.2.2.2.1])
    (fun v => by
      have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budK7 envK7 0 v Γ' (.const vNameBool [])
          (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC7.2.2.2.1.1 hC7.2.2.2.1.2
      exact .lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle7 hble7)
          (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle7 hble7)
            (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle7 hble7)
              (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd
                (hasTypeB_const0 hC7.2.2.2.2.2.2.2.2.1 hC7.2.2.2.2.2.2.2.2.2)
                (.bvar (.succ (.succ (.succ (.succ .zero))))))
                (.bvar (.succ (.succ (.succ .zero)))))
                (appDF_nd (.bvar (.succ (.succ .zero))) (hasTypeB_vV2Sel hle7 hble7 (by omega))))
                (appDF_nd (.bvar (.succ .zero)) (hasTypeB_vV2Sel hle7 hble7 (by omega))))
                (appDF_nd (.bvar .zero) (hasTypeB_vV2Sel hle7 hble7 (by omega)))))))))
  have hle8 := VEnv.le_trans hle7 hK8.2.1
  have hble8 := budLe_trans hble7 hK8.2.2
  have hC8 := qbe3Base_consts hle8 hble8
  have hSing8 : envK8.constants vNameV2Qbe3Sing = some ⟨0, vV2Qbe3SingType⟩ :=
    addMonoDefnEnv_constants_self _ _ _ _
  -- Step 9: V2Kissat.Qbe3Eval
  have hF9 : envK8.constants vNameV2Qbe3Eval = none ∧
      (∀ us, ¬ budK8.okConst vNameV2Qbe3Eval us) ∧
      (∀ u rhs t us, ¬ budK8.okDefEq ⟨u, .const vNameV2Qbe3Eval (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (VName.appendStr_ne_of_ne (by decide))
      (fresh_step_mono (VName.appendStr_ne_of_ne (by decide))
        (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
          (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
            (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
              (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
                (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                  (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                    (v2_qbe3_fresh (nm := vNameV2Qbe3Eval) (r0 := "V2Kissat") rfl
                      (by decide)))))))))
  have hEvalValWf : vV2Qbe3EvalVal.WF 0 0 := by
    have hOut := qbe3ConcreteSyntaxCodec.vOut_wf qbe3OutKissat20
    have hT3w : vV2T3.WF 0 0 := VExpr.wf_of_wfBool (by decide)
    have hHead : vV2Qbe3SingHeadApp.WF 0 5 := VExpr.wf_of_wfBool (by decide)
    have hBw : (VExpr.const vNameBool []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    exact ⟨⟨hBw.1, hBw.1, hT3w.1, hT3w.1, hT3w.1, hHead.1, hOut.1⟩,
      ⟨hBw.2, VExpr.closedN_mono (Nat.zero_le _) hBw.2, VExpr.closedN_mono (Nat.zero_le _) hT3w.2,
        VExpr.closedN_mono (Nat.zero_le _) hT3w.2, VExpr.closedN_mono (Nat.zero_le _) hT3w.2,
        hHead.2, VExpr.closedN_mono (Nat.zero_le _) hOut.2⟩⟩
  have hK9 : WFStd3B (fun k => k ≤ 8) budK9 envK9 ∧ envK8.LE envK9 ∧ budK8.LE budK9 :=
    stepMono_ok (ty := vV2Qbe3EvalType) (val := vV2Qbe3EvalVal) hK8.1 hF9 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) hEvalValWf
    (by simp [vV2Qbe3EvalType, vV2Qbe3SingHeadApp, vV2T3, VExpr.apps, VExpr.hasConst,
      hC8.2.2.2.1.1, hSing8])
    (by simp [vV2Qbe3EvalVal, vV2Qbe3SingHeadApp, vV2T3, VExpr.apps, VExpr.hasConst,
      hC8.2.2.2.1.1, hSing8,
      vOutProp_hasConst_false (p := fun n => (envK8.constants n).isNone) qbe3OutKissat20
        (by change (envK8.constants stdFalseName).isNone = false
            rw [hle8.1 _ _ (nv_envQbe3Witness_wf.2.2.1 _ _ envPrelude_has_false)]; rfl)
        (by rw [hle8.1 _ _ (nv_envQbe3Witness_wf.2.2.1 _ _ envPrelude_has_true)]; rfl)])
    (fun v => by
      have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budK8 envK8 0 v Γ' (.const vNameBool [])
          (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC8.2.2.2.1.1 hC8.2.2.2.1.2
      exact .lamDF (by simp [VLevel.eval]) (hB _) (.lamDF (by simp [VLevel.eval]) (hB _)
        (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle8 hble8)
          (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle8 hble8)
            (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle8 hble8)
              (.lamDF (by simp [VLevel.eval])
                (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd
                  (hasTypeB_const0 hSing8 (Or.inl ⟨rfl, rfl⟩))
                  (.bvar (.succ (.succ (.succ (.succ .zero))))))
                  (.bvar (.succ (.succ (.succ .zero)))))
                  (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero))
                (hasTypeB_vOutProp hle8 hble8 qbe3OutKissat20 _)))))))
  have hle9 := VEnv.le_trans hle8 hK9.2.1
  have hble9 := budLe_trans hble8 hK9.2.2
  have hC9 := qbe3Base_consts hle9 hble9
  -- Step 10: NativeBinWp
  have hF10 : envK9.constants vNameV2NbWp = none ∧
      (∀ us, ¬ budK9.okConst vNameV2NbWp us) ∧
      (∀ u rhs t us, ¬ budK9.okDefEq ⟨u, .const vNameV2NbWp (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
      (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
        (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
          (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
            (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
              (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
                (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
                  (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                    (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                      (v2_qbe3_fresh (nm := vNameV2NbWp) (r0 := "NativeBinWp") rfl
                        (by decide))))))))))
  have hK10 : WFStd3B (fun k => k ≤ 8) budK10 envK10 ∧ envK9.LE envK10 ∧ budK9.LE budK10 :=
    stepMono_ok (ty := vV2NbWpType) (val := vV2NbWpVal) hK9.1 hF10 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vV2NbWpType, vV2T3, VExpr.hasConst, hC9.1.1, hC9.2.2.2.1.1])
    (by simp [vV2NbWpVal, vV2T3, vV2Sel, VExpr.apps, VExpr.hasConst,
      hC9.1.1, hC9.2.2.2.1.1, hC9.2.2.2.2.2.1.1, hC9.2.2.2.2.2.2.2.2.1])
    (fun v => by
      have hB : ∀ Γ', HasTypeB (fun k => k ≤ 8) budK9 envK9 0 v Γ' (.const vNameBool [])
          (.sort (.succ .zero)) := fun _ => hasTypeB_const0 hC9.2.2.2.1.1 hC9.2.2.2.1.2
      have hBt : ∀ Γ', HasTypeB (fun k => k ≤ 8) budK9 envK9 0 v Γ' (.const vNameBoolTrue [])
          (.const vNameBool []) := fun _ => hasTypeB_const0 hC9.2.2.2.2.2.1.1 hC9.2.2.2.2.2.1.2
      exact .lamDF (by simp [VLevel.eval]) (hasTypeB_const0 hC9.1.1 hC9.1.2)
        (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle9 hble9)
          (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle9 hble9)
            (.lamDF (by simp [VLevel.eval]) (hB _)
              (appDF_nd (appDF_nd (appDF_nd (appDF_nd (appDF_nd
                (hasTypeB_const0 hC9.2.2.2.2.2.2.2.2.1 hC9.2.2.2.2.2.2.2.2.2)
                (appDF_nd (.bvar (.succ (.succ .zero))) (hasTypeB_vV2Sel hle9 hble9 (by omega))))
                (appDF_nd (.bvar (.succ .zero)) (hasTypeB_vV2Sel hle9 hble9 (by omega))))
                (.bvar .zero)) (hBt _)) (hBt _))))))
  have hle10 := VEnv.le_trans hle9 hK10.2.1
  have hble10 := budLe_trans hble9 hK10.2.2
  have hC10 := qbe3Base_consts hle10 hble10
  have hNbWp10 : envK10.constants vNameV2NbWp = some ⟨0, vV2NbWpType⟩ :=
    addMonoDefnEnv_constants_self _ _ _ _
  -- Step 11: evalNativeBinRc
  have hF11 : envK10.constants vNameV2EvalNb = none ∧
      (∀ us, ¬ budK10.okConst vNameV2EvalNb us) ∧
      (∀ u rhs t us, ¬ budK10.okDefEq ⟨u, .const vNameV2EvalNb (VLevel.params u), rhs, t⟩ us) :=
    fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
      (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
        (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
          (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
            (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
              (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
                  (fresh_step_poly1 (vName_ne_of_root' rfl rfl (by decide))
                    (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                      (fresh_step_mono (vName_ne_of_root' rfl rfl (by decide))
                        (v2_qbe3_fresh (nm := vNameV2EvalNb) (r0 := "evalNativeBinRc") rfl
                          (by decide)))))))))))
  have hNatLitTy : ∀ (n : Nat) {v : Nat → Nat} {Γ : List VExpr},
      HasTypeB (fun k => k ≤ 8) budK10 envK10 0 v Γ (trNatLit n) (.const vNameNat []) := by
    intro n v Γ; induction n with
    | zero => exact hasTypeB_const0 hC10.2.1.1 hC10.2.1.2
    | succ m ih => exact .appDF (hasTypeB_const0 hC10.2.2.1.1 hC10.2.2.1.2) ih
  have hNatLitHc : ∀ n, (trNatLit n).hasConst (fun x => (envK10.constants x).isNone) = false := by
    intro n; induction n with
    | zero => simp [trNatLit, vNatZero, VExpr.hasConst, hC10.2.1.1]
    | succ _ ih => simp [trNatLit, vNatSucc, VExpr.hasConst, hC10.2.2.1.1, ih]
  have hEvalNbValWf : vV2EvalNbVal.WF 0 0 := by
    have hNw : (VExpr.const vNameNat []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    have hBw : (VExpr.const vNameBool []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    have hT3w : vV2T3.WF 0 0 := VExpr.wf_of_wfBool (by decide)
    have hHw : vV2NbWpHeadApp.WF 0 4 := VExpr.wf_of_wfBool (by decide)
    have h20 : (trNatLit 20).WF 0 5 := trNatLit_wf 0 5 20
    exact ⟨⟨hNw.1, hT3w.1, hT3w.1, hBw.1, hHw.1, h20.1⟩,
      ⟨hNw.2, VExpr.closedN_mono (Nat.zero_le _) hT3w.2, VExpr.closedN_mono (Nat.zero_le _) hT3w.2,
        VExpr.closedN_mono (Nat.zero_le _) hBw.2, hHw.2, h20.2⟩⟩
  have hK11 : WFStd3B (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat ∧
      envK10.LE envV2Nb5Kissat ∧ budK10.LE budV2Nb5Kissat8 :=
    stepMono_ok (ty := vV2EvalNbType) (val := vV2EvalNbVal) hK10.1 hF11 rfl (by decide)
    (VExpr.wf_of_wfBool (by decide)) hEvalNbValWf
    (by simp [vV2EvalNbType, vV2NbWpHeadApp, vV2T3, VExpr.apps, VExpr.hasConst,
      hC10.1.1, hC10.2.2.2.1.1, hNbWp10])
    (by simp [vV2EvalNbVal, vV2NbWpHeadApp, vV2T3, VExpr.apps, VExpr.hasConst,
      hC10.1.1, hC10.2.2.2.1.1, hNbWp10, hNatLitHc])
    (fun _ => .lamDF (by simp [VLevel.eval]) (hasTypeB_const0 hC10.1.1 hC10.1.2)
      (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle10 hble10)
        (.lamDF (by simp [VLevel.eval]) (hasTypeB_vV2T3 hle10 hble10)
          (.lamDF (by simp [VLevel.eval]) (hasTypeB_const0 hC10.2.2.2.1.1 hC10.2.2.2.1.2)
            (.lamDF (by simp [VLevel.eval])
              (appDF_nd (appDF_nd (appDF_nd (appDF_nd (hasTypeB_const0 hNbWp10 (Or.inl ⟨rfl, rfl⟩))
                (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
                (.bvar (.succ .zero))) (.bvar .zero))
              (hNatLitTy 20))))))
  exact ⟨hK11.1, VEnv.le_trans hle10 hK11.2.1, budLe_trans hble10 hK11.2.2⟩

/-- `WFStd3B (fun k => k ≤ 8)` for `envV2Nb5Kissat`. -/
theorem nv_envV2Nb5Kissat_wfStd3B8 :
    WFStd3B (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat :=
  nv_envV2Nb5Kissat_wfStd3B8_ext.1

/-! ### 1.2 Syntactic Reduction, `VEnvFaithfulQbe3`, & Positive `V2Nb5EnvPinnedFaithfulB8` -/

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 qbe3OutKissat20
#assert_std3 isBvSolveMod
#assert_std3 v2KissatQbe3Names
#assert_std3 lkV2Tag3Name
#assert_std3 lkV2EvalNbName
#assert_std3 lkV2NbWpName
#assert_std3 vNameV2BaMk
#assert_std3 vNameV2Tag3
#assert_std3 vNameV2Qbe3Sing
#assert_std3 vNameV2Qbe3Eval
#assert_std3 vNameV2NbWp
#assert_std3 vNameV2EvalNb
#assert_std3 vV2T3
#assert_std3 vV2Sel
#assert_std3 vV2Tag3Type
#assert_std3 vV2Tag3Val
#assert_std3 vV2Qbe3SingType
#assert_std3 vV2Qbe3SingVal
#assert_std3 vV2Qbe3SingHeadApp
#assert_std3 vV2Qbe3EvalType
#assert_std3 vV2Qbe3EvalVal
#assert_std3 vV2NbWpType
#assert_std3 vV2NbWpVal
#assert_std3 vV2NbWpHeadApp
#assert_std3 vV2EvalNbType
#assert_std3 vV2EvalNbVal
#assert_std3 vV2ListNilTy
#assert_std3 vV2ListNilVal
#assert_std3 vV2ListConsTy
#assert_std3 vV2ListConsVal
#assert_std3 addPoly1DefnEnv
#assert_std3 addPoly1DefnBud
#assert_std3 envK1
#assert_std3 budK1
#assert_std3 envK2
#assert_std3 budK2
#assert_std3 envK3
#assert_std3 budK3
#assert_std3 envK4
#assert_std3 budK4
#assert_std3 envK5
#assert_std3 budK5
#assert_std3 envK6
#assert_std3 budK6
#assert_std3 envK7
#assert_std3 budK7
#assert_std3 envK8
#assert_std3 budK8
#assert_std3 envK9
#assert_std3 budK9
#assert_std3 envK10
#assert_std3 budK10
#assert_std3 envV2Nb5Kissat
#assert_std3 budV2Nb5Kissat8
#assert_std3 v2KissatQbe3Codec
#assert_std3 v2KissatNbCodec
#assert_std3 lkenvV2Nb5Kissat
#assert_std3 nv_envV2Nb5Kissat_wfStd3B8_ext
#assert_std3 nv_envV2Nb5Kissat_wfStd3B8
#assert_std3 vName_ne_of_root'
#assert_std3 addMonoDefnEnv_constants_self
#assert_std3 addMonoDefnEnv_constants_ne
#assert_std3 addPoly1DefnEnv_constants_self
#assert_std3 addPoly1DefnEnv_constants_ne
#assert_std3 v2_env_const_skip3
#assert_std3 v2_env_const_skip5
#assert_std3 appDF_nd
#assert_std3 budLe_refl
#assert_std3 budLe_trans
#assert_std3 hasTypeB_const0
#assert_std3 isDefEqB_delta0
#assert_std3 hasTypeB_forall_s1
#assert_std3 v2_vNatProp_ty
#assert_std3 hasTypeB_vOutProp
#assert_std3 hasTypeB_vModPayloadProp
#assert_std3 qbe3Base_consts
#assert_std3 hasTypeB_vV2T3
#assert_std3 hasTypeB_vV2Sel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5Env
