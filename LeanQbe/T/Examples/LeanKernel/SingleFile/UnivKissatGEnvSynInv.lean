/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvHead
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Syntactic Inversion & Constant-Type Congruence for 10-Decl `envKissat10Param`
(`SingleFile/UnivKissatGEnvSynInv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) proofs of:

1. **`defEqsSynInvB_kissat10Param`**: full `DefEqsSynInvB` across all 15 `VDefEq`s and all 22
   constants of `envKissat10Param` under `Kissat10BudOk` (uniformly covering BOTH Regime A
   concrete `budKissat10`/`InBound8` and Regime B unbounded `VBudget.top`).
2. **`defEqsLamInvCastB_kissat10Param`**: `DefEqsLamInvCastB` for arbitrary `oc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness (vNameUInt64W vUInt64DfW)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvHead

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvSynInv leaked arch imports: {arch.toList}"

public section

section SynInvSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget)

include H in
private theorem ibImax {a b : Nat} (ha : InBound a) (hb : InBound b) :
    InBound (if b = 0 then 0 else Nat.max a b) := by
  by_cases hb0 : b = 0
  · simp [hb0, H.inBound_zero]
  · simp only [hb0, ↓reduceIte]
    by_cases hle : a ≤ b
    · simpa [Nat.max_eq_right hle] using hb
    · simpa [Nat.max_eq_left (Nat.le_of_not_le hle)] using ha

include H in
private theorem hB0 (v : Nat → Nat) : InBound (VLevel.zero.eval v) := H.inBound_zero

include H in
private theorem hB1 (v : Nat → Nat) : InBound ((VLevel.succ .zero).eval v) := H.inBound_one

private theorem na_lt0 (m : Nat) : ¬ (m + 1 < 0) := by omega
private theorem na_lt1 (m : Nat) : ¬ (m + 2 < 1) := by omega
private theorem na_lt2 (m : Nat) : ¬ (m + 3 < 2) := by omega
private theorem na_lt3 (m : Nat) : ¬ (m + 4 < 3) := by omega
private theorem na_lt4 (m : Nat) : ¬ (m + 5 < 4) := by omega
private theorem na_lt5 (m : Nat) : ¬ (m + 6 < 5) := by omega
private theorem na_eq0 (m : Nat) : ¬ (m + 1 = 0) := by omega
private theorem na_eq1 (m : Nat) : ¬ (m + 2 = 1) := by omega
private theorem na_eq2 (m : Nat) : ¬ (m + 3 = 2) := by omega
private theorem na_eq3 (m : Nat) : ¬ (m + 4 = 3) := by omega
private theorem na_eq4 (m : Nat) : ¬ (m + 5 = 4) := by omega
private theorem na_eq5 (m : Nat) : ¬ (m + 6 = 5) := by omega
private theorem na_sub1 (m : Nat) : m + 1 - 1 = m := by omega
private theorem na_sub2 (m : Nat) : m + 2 - 1 = m + 1 := by omega
private theorem na_sub3 (m : Nat) : m + 3 - 1 = m + 2 := by omega
private theorem na_sub4 (m : Nat) : m + 4 - 1 = m + 3 := by omega
private theorem na_sub5 (m : Nat) : m + 5 - 1 = m + 4 := by omega
private theorem na_sub6 (m : Nat) : m + 6 - 1 = m + 5 := by omega

/-! ## 1. Shared Basic Typing & Literal Helpers -/

private theorem kissat10_defeqs_cases {symNat b0Nat b1Nat workCap ret : Nat} {df : VDefEq}
    (hdf : (envKissat10Param symNat b0Nat b1Nat workCap ret ret).defeqs df) :
    df = natIotaZeroDfK ∨ df = natIotaSuccDfK ∨
    df = struct1IotaDfK vNameString vNameStringMk ∨
    df = struct1EtaDfK vNameString vNameStringMk ∨
    df = struct1ProjRedDfK vNameString vNameStringMk ∨
    df = vUInt64DfW ∨
    df = struct1IotaDfK vNameByteArray vNameByteArrayMk ∨
    df = struct1EtaDfK vNameByteArray vNameByteArrayMk ∨
    df = struct1ProjRedDfK vNameByteArray vNameByteArrayMk ∨
    df = eqIotaDfK ∨ df = eqKDfK ∨
    df = wpIotaDfK symNat b0Nat b1Nat workCap ∨ df = wpKDfK symNat b0Nat b1Nat workCap ∨
    df = vEvalBinDf ret ∨ df = vBvSolveDf symNat := by
  simp only [envKissat10Param_defeqs_iff, envKissat9Param_defeqs_iff,
    envKissat8Param_defeqs_iff, envKissat7Param_defeqs_iff, envKissat6_defeqs_iff,
    envKissat5_defeqs_iff, envKissat4_defeqs_iff, envKissat3_defeqs_iff,
    envKissat2_defeqs_iff] at hdf
  grind

include H in
private theorem hasTypeB_natToU64 {U : Nat} {v : Nat → Nat} {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {Γ : List VExpr} {e : VExpr}
    (he : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      e (.const vNameNat [])) :
    HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      e (.const vNameUInt64W []) := by
  obtain ⟨_, _, _, _, _, _, hWpE, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hEq : IsDefEqB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      (.const vNameNat []) (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        (IsDefEqB.extra (InBound := InBound) (bud := bud)
          (env := envKissat10Param symNat b0Nat b1Nat workCap ret ret) (U := U) (v := v) (Γ := Γ)
          (ls := []) hWpE.hdU rfl (fun _ h => nomatch h) hWpE.hokDU))
  exact .defeq (u := .succ .zero) H.inBound_one hEq he

private theorem hasTypeB_vSymExpr {U : Nat} {v : Nat → Nat} {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret) (Γ : List VExpr) (n : Nat) :
    HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      (vSymExpr n) (.const vNameString []) := by
  obtain ⟨_, _, _, _, _, _, hWpE, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hC : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      (.const vNameStringMk []) (.forallE (.const vNameNat []) (.const vNameString [])) :=
    .constDF hWpE.hStr.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokSmk
  simpa [HasTypeB, vSymExpr, VExpr.inst] using
    IsDefEqB.appDF hC (hasTypeB_trNatLit bud _ U v hWpE Γ n)

private theorem hasTypeB_vBAExpr {U : Nat} {v : Nat → Nat} {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret) (Γ : List VExpr) (n : Nat) :
    HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      (vBAExpr n) (.const vNameByteArray []) := by
  obtain ⟨_, _, _, _, _, _, hWpE, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hC : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      (.const vNameByteArrayMk []) (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
    .constDF hWpE.hBA.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokBAmk
  simpa [HasTypeB, vBAExpr, VExpr.inst] using
    IsDefEqB.appDF hC (hasTypeB_trNatLit bud _ U v hWpE Γ n)

private theorem hasTypeB_wpApp {U : Nat} {v : Nat → Nat} {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {Γ : List VExpr} {es eb0 eb1 ew : VExpr}
    (hs : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      es (.const vNameString []))
    (hb0 : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      eb0 (.const vNameByteArray []))
    (hb1 : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      eb1 (.const vNameByteArray []))
    (hw : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      ew (.const vNameUInt64W [])) :
    HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      (VExpr.apps (.const vNameNativeBinWp []) [es, eb0, eb1, ew]) (.sort .zero) := by
  obtain ⟨_, _, _, _, _, _, hWpE, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hW : HasTypeB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v Γ
      (.const vNameNativeBinWp []) wpIndTyK :=
    .constDF hWpE.hcWp rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokWp
  have h1 := IsDefEqB.appDF hW hs; simp only [VExpr.inst] at h1
  have h2 := IsDefEqB.appDF h1 hb0; simp only [VExpr.inst] at h2
  have h3 := IsDefEqB.appDF h2 hb1; simp only [VExpr.inst] at h3
  have h4 := IsDefEqB.appDF h3 hw; simp only [VExpr.inst] at h4
  simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using h4

/-! ## 2. Per-Family `lam_ty` Helpers (`Nat`, `Struct1`, `Eq`, `NativeBinWp`, Defns) -/

include H in
private theorem kissat10_lam_nat {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {k : Nat} (hBkS : InBound (k + 1)) (hokR : bud.okConst vNameNat.mkRec [k]) :
    let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
    let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
    (let df := natIotaZeroDfK
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) ∧
    (let df := natIotaSuccDfK
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
  obtain ⟨_, _, hcNR, _, _, _, hWpE, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hv0 : v0 0 = k := rfl
  have hBk : InBound k := H.inBound_down (Nat.le_succ k) hBkS
  have hNTy : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokN
  have hZTy : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .constDF hWpE.hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokZ
  have hSTy : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .constDF hWpE.hStr.hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokS
  have hRTy : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameNat.mkRec [.param 0]) natRecTyK :=
    fun Γ => by
      have h0 : HasTypeB InBound bud env 1 v0 Γ (.const vNameNat.mkRec [.param 0])
          (natRecTyK.instL [.param 0]) :=
        .constDF hcNR rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
          (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
          (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv0] using hokR)
      simpa [HasTypeB, natRecTyK, VExpr.instL, VLevel.inst] using h0
  let motA : VExpr := .forallE (.const vNameNat []) (.sort (.param 0))
  let mzA : VExpr := .app (.bvar 0) (.const vNameNatZero [])
  let msA : VExpr := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
    (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
  have hMot : HasTypeB InBound bud env 1 v0 [] motA
      (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    .forallEDF H.inBound_one (by simpa [VLevel.eval, hv0] using hBkS) (hNTy [])
      (.sortDF (Nat.zero_lt_one) (Nat.zero_lt_one) (VLevel.equiv_refl _)
        (by simpa [VLevel.eval, hv0] using hBkS))
  have hMotU : InBound ((VLevel.imax (.succ .zero) (.succ (.param 0))).eval v0) := by
    simp only [VLevel.eval, hv0]; exact ibImax H H.inBound_one hBkS
  have hMz : HasTypeB InBound bud env 1 v0 [motA] mzA (.sort (.param 0)) := by
    have h0 : HasTypeB InBound bud env 1 v0 [motA] (.bvar 0) motA := by
      simpa [HasTypeB, motA, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (VLookup.zero (Γ := []) (A := motA)))
    simpa [HasTypeB, mzA, VExpr.inst] using IsDefEqB.appDF h0 (hZTy _)
  have hMs : HasTypeB InBound bud env 1 v0 [mzA, motA] msA
      (.sort (.imax (.succ .zero) (.imax (.param 0) (.param 0)))) := by
    have hM2 : HasTypeB InBound bud env 1 v0 [.const vNameNat [], mzA, motA] (.bvar 2) motA := by
      simpa [HasTypeB, motA, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := motA)))))
    have hn0 : HasTypeB InBound bud env 1 v0 [.const vNameNat [], mzA, motA] (.bvar 0)
        (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.zero (Γ := [mzA, motA]) (A := .const vNameNat [])))
    have hP0 : HasTypeB InBound bud env 1 v0 [.const vNameNat [], mzA, motA]
        (.app (.bvar 2) (.bvar 0)) (.sort (.param 0)) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hM2 hn0
    have hM3 : HasTypeB InBound bud env 1 v0
        [.app (.bvar 2) (.bvar 0), .const vNameNat [], mzA, motA] (.bvar 3) motA := by
      simpa [HasTypeB, motA, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.succ (.zero (Γ := []) (A := motA))))))
    have hn1 : HasTypeB InBound bud env 1 v0
        [.app (.bvar 2) (.bvar 0), .const vNameNat [], mzA, motA] (.bvar 1)
        (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.zero (Γ := [mzA, motA]) (A := .const vNameNat []))))
    have hSn1 : HasTypeB InBound bud env 1 v0
        [.app (.bvar 2) (.bvar 0), .const vNameNat [], mzA, motA]
        (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) hn1
    have hPS : HasTypeB InBound bud env 1 v0
        [.app (.bvar 2) (.bvar 0), .const vNameNat [], mzA, motA]
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort (.param 0)) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hM3 hSn1
    exact .forallEDF H.inBound_one (ibImax H hBk hBk) (hNTy _)
      (.forallEDF hBk hBk hP0 hPS)
  have hMsU : InBound ((VLevel.imax (.succ .zero) (.imax (.param 0) (.param 0))).eval v0) := by
    simp only [VLevel.eval, hv0]; exact ibImax H H.inBound_one (ibImax H hBk hBk)
  have hRecApp : ∀ (Γ0 : List VExpr) (mIdx zIdx sIdx : Nat) (x : VExpr),
      HasTypeB InBound bud env 1 v0 Γ0 (.bvar mIdx) motA →
      HasTypeB InBound bud env 1 v0 Γ0 (.bvar zIdx) (.app (.bvar mIdx) (.const vNameNatZero [])) →
      HasTypeB InBound bud env 1 v0 Γ0 (.bvar sIdx)
        (.forallE (.const vNameNat []) (.forallE (.app (.bvar (mIdx + 1)) (.bvar 0))
          (.app (.bvar (mIdx + 2)) (.app (.const vNameNatSucc []) (.bvar 1))))) →
      HasTypeB InBound bud env 1 v0 Γ0 x (.const vNameNat []) →
      HasTypeB InBound bud env 1 v0 Γ0
        (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar mIdx)) (.bvar zIdx))
          (.bvar sIdx)) x) (.app (.bvar mIdx) x) := fun Γ0 mIdx zIdx sIdx x hm hz hs hx => by
    have h1 := IsDefEqB.appDF (hRTy Γ0) hm
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, Nat.add_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 hz
    simp only [VExpr.inst, Nat.reduceLT,
      Nat.reduceAdd, na_lt1, na_lt2, na_eq1, na_eq2, na_sub2,
      ↓reduceIte, Nat.add_assoc] at h2
    have h3 := IsDefEqB.appDF h2 hs
    simp only [VExpr.inst, Nat.reduceLT,
      Nat.reduceAdd, na_lt1, na_eq1, na_sub2, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3 hx
    simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, Nat.zero_le, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero, na_lt0, na_eq0,
      na_sub1, ↓reduceIte] using h4
  have hG3m : HasTypeB InBound bud env 1 v0 [msA, mzA, motA] (.bvar 2) motA := by
    simpa [HasTypeB, motA, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.succ (.zero (Γ := []) (A := motA)))))
  have hG3z : HasTypeB InBound bud env 1 v0 [msA, mzA, motA] (.bvar 1)
      (.app (.bvar 2) (.const vNameNatZero [])) := by
    simpa [HasTypeB, mzA, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.zero (Γ := [motA]) (A := mzA))))
  have hG3s : HasTypeB InBound bud env 1 v0 [msA, mzA, motA] (.bvar 0)
      (.forallE (.const vNameNat []) (.forallE (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 4) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
    simpa [HasTypeB, msA, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := [mzA, motA]) (A := msA)))
  have hG4m : HasTypeB InBound bud env 1 v0 [.const vNameNat [], msA, mzA, motA]
      (.bvar 3) motA := by
    simpa [HasTypeB, motA, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.succ (.succ (.zero (Γ := []) (A := motA))))))
  have hG4z : HasTypeB InBound bud env 1 v0 [.const vNameNat [], msA, mzA, motA] (.bvar 2)
      (.app (.bvar 3) (.const vNameNatZero [])) := by
    simpa [HasTypeB, mzA, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.succ (.zero (Γ := [motA]) (A := mzA)))))
  have hG4s : HasTypeB InBound bud env 1 v0 [.const vNameNat [], msA, mzA, motA] (.bvar 1)
      (.forallE (.const vNameNat []) (.forallE (.app (.bvar 4) (.bvar 0))
        (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
    simpa [HasTypeB, msA, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.zero (Γ := [mzA, motA]) (A := msA))))
  have hG4n : HasTypeB InBound bud env 1 v0 [.const vNameNat [], msA, mzA, motA] (.bvar 0)
      (.const vNameNat []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := [msA, mzA, motA]) (A := .const vNameNat [])))
  have hG4Sn : HasTypeB InBound bud env 1 v0 [.const vNameNat [], msA, mzA, motA]
      (.app (.const vNameNatSucc []) (.bvar 0)) (.const vNameNat []) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) hG4n
  refine ⟨⟨fun A b h => ?_, fun A b h => ?_⟩, ⟨fun A b h => ?_, fun A b h => ?_⟩⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
      hMot, .lamDF (u := .param 0) hBk hMz
        (.lamDF hMsU hMs (hRecApp _ 2 1 0 _ hG3m hG3z hG3s (hZTy _)))⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
      hMot, .lamDF (u := .param 0) hBk hMz (.lamDF hMsU hMs hG3z)⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
      hMot, .lamDF (u := .param 0) hBk hMz
        (.lamDF hMsU hMs (.lamDF (u := .succ .zero) H.inBound_one (hNTy _)
          (hRecApp _ 3 2 1 _ hG4m hG4z hG4s hG4Sn)))⟩
  · injection h with hA hb; subst hA; subst hb
    have hIH := hRecApp _ 3 2 1 _ hG4m hG4z hG4s hG4n
    have hStep1 := IsDefEqB.appDF hG4s hG4n
    simp only [VExpr.inst, VExpr.liftN, ↓reduceIte] at hStep1
    have hStep2 := IsDefEqB.appDF hStep1 hIH
    simp only [VExpr.inst] at hStep2
    exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
      hMot, .lamDF (u := .param 0) hBk hMz
        (.lamDF hMsU hMs (.lamDF (u := .succ .zero) H.inBound_one (hNTy _) hStep2))⟩

include H in
private theorem kissat10_lam_struct1 {env : Spec.VEnv} {tyNm ctorNm : VName}
    (hE : GStruct1Env bud env tyNm ctorNm) :
    (∀ (k : Nat), InBound (k + 1) → bud.okConst tyNm.mkRec [k] →
      let df := struct1IotaDfK tyNm ctorNm
      let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
      (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
        df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
      (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
        df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud env df.uvars v0 [A] b B)) ∧
    (let df := struct1EtaDfK tyNm ctorNm
     let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) ∧
    (let df := struct1ProjRedDfK tyNm ctorNm
     let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) := by
  have hNTy : ∀ U v Γ, HasTypeB InBound bud env U v Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ _ _ => .constDF hE.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokN
  have hTTy : ∀ U v Γ, HasTypeB InBound bud env U v Γ (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ _ _ => .constDF hE.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokT
  have hCTy : ∀ U v Γ, HasTypeB InBound bud env U v Γ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ _ _ => .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  refine ⟨fun k hBkS hokR => ?_, ⟨fun A b h => ?_, fun A b h => ?_⟩,
    ⟨fun A b h => ?_, fun A b h => ?_⟩⟩
  · let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
    have hv0 : v0 0 = k := rfl
    have hBk : InBound k := H.inBound_down (Nat.le_succ k) hBkS
    let motA : VExpr := .forallE (.const tyNm []) (.sort (.param 0))
    let minA : VExpr := .forallE (.const vNameNat [])
      (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))
    have hMot : HasTypeB InBound bud env 1 v0 [] motA
        (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallEDF H.inBound_one (by simpa [VLevel.eval, hv0] using hBkS) (hTTy _ _ _)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
          (by simpa [VLevel.eval, hv0] using hBkS))
    have hMotU : InBound ((VLevel.imax (.succ .zero) (.succ (.param 0))).eval v0) := by
      simp only [VLevel.eval, hv0]; exact ibImax H H.inBound_one hBkS
    have hMin : HasTypeB InBound bud env 1 v0 [motA] minA
        (.sort (.imax (.succ .zero) (.param 0))) := by
      have hm1 : HasTypeB InBound bud env 1 v0 [.const vNameNat [], motA] (.bvar 1) motA := by
        simpa [HasTypeB, motA, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
            (.succ (.zero (Γ := []) (A := motA))))
      have hn0 : HasTypeB InBound bud env 1 v0 [.const vNameNat [], motA] (.bvar 0)
          (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
            (.zero (Γ := [motA]) (A := .const vNameNat [])))
      have hc0 : HasTypeB InBound bud env 1 v0 [.const vNameNat [], motA]
          (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hn0
      exact .forallEDF H.inBound_one hBk (hNTy _ _ _)
        (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1 hc0)
    have hMinU : InBound ((VLevel.imax (.succ .zero) (.param 0)).eval v0) := by
      simp only [VLevel.eval, hv0]; exact ibImax H H.inBound_one hBk
    have hG3m : HasTypeB InBound bud env 1 v0 [.const vNameNat [], minA, motA] (.bvar 2) motA := by
      simpa [HasTypeB, motA, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := motA)))))
    have hG3f : HasTypeB InBound bud env 1 v0 [.const vNameNat [], minA, motA] (.bvar 1)
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.app (.const ctorNm []) (.bvar 0)))) := by
      simpa [HasTypeB, minA, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.zero (Γ := [motA]) (A := minA))))
    have hG3n : HasTypeB InBound bud env 1 v0 [.const vNameNat [], minA, motA] (.bvar 0)
        (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.zero (Γ := [minA, motA]) (A := .const vNameNat [])))
    have hG3c : HasTypeB InBound bud env 1 v0 [.const vNameNat [], minA, motA]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hG3n
    have hRTy : HasTypeB InBound bud env 1 v0 [.const vNameNat [], minA, motA]
        (.const tyNm.mkRec [.param 0]) (struct1RecTyK tyNm ctorNm) := by
      have h0 : HasTypeB InBound bud env 1 v0 [.const vNameNat [], minA, motA]
          (.const tyNm.mkRec [.param 0]) ((struct1RecTyK tyNm ctorNm).instL [.param 0]) :=
        .constDF hE.hcR rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
          (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
          (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv0] using hokR)
      simpa [HasTypeB, struct1RecTyK, VExpr.instL, VLevel.inst] using h0
    refine ⟨fun A b h => ?_, fun A b h => ?_⟩
    · injection h with hA hb; subst hA; subst hb
      have h1 := IsDefEqB.appDF hRTy hG3m
      simp only [VExpr.inst, VExpr.liftN, ↓reduceIte] at h1
      have h2 := IsDefEqB.appDF h1 hG3f
      simp only [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 hG3c
      simp only [VExpr.inst] at h3
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
        hMot, .lamDF hMinU hMin (.lamDF (u := .succ .zero) H.inBound_one (hNTy _ _ _) h3)⟩
    · injection h with hA hb; subst hA; subst hb
      have hfn := IsDefEqB.appDF hG3f hG3n
      simp only [VExpr.inst, VExpr.liftN, ↓reduceIte] at hfn
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
        hMot, .lamDF hMinU hMin (.lamDF (u := .succ .zero) H.inBound_one (hNTy _ _ _) hfn)⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound bud env 0 v0 [.const tyNm []] (.bvar 0) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const tyNm [])))
    exact ⟨.succ .zero, .const tyNm [], trivial, H.inBound_one, rfl, hTTy _ _ _, hx⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound bud env 0 v0 [.const tyNm []] (.bvar 0) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const tyNm [])))
    have hp := struct1_proj0_congr H bud env 0 v0 tyNm ctorNm hE hx
    exact ⟨.succ .zero, .const tyNm [], trivial, H.inBound_one, rfl, hTTy _ _ _,
      by simpa [HasTypeB, struct1EtaDfK, v0, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hp⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound bud env 0 v0 [.const vNameNat []]
        (.bvar 0) (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const vNameNat [])))
    have hc : HasTypeB InBound bud env 0 v0 [.const vNameNat []]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hx
    exact ⟨.succ .zero, .const vNameNat [], trivial, H.inBound_one, rfl, hNTy _ _ _,
      struct1_proj0_congr H bud env 0 v0 tyNm ctorNm hE hc⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound bud env 0 v0 [.const vNameNat []]
        (.bvar 0) (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const vNameNat [])))
    exact ⟨.succ .zero, .const vNameNat [], trivial, H.inBound_one, rfl, hNTy _ _ _, hx⟩

include H in
private theorem kissat10_lam_eq {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {u0 k0 : Nat} (hBuS : InBound (u0 + 1)) (hBkS : InBound (k0 + 1))
    (hokEq : bud.okConst vNameEq [k0]) (hokRefl : bud.okConst vNameEqRefl [k0])
    (hokRec : bud.okConst vNameEq.mkRec [u0, k0]) :
    let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
    let v0 : Nat → Nat := fun i => ([u0, k0] : List Nat).getD i 0
    (let df := eqIotaDfK
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) ∧
    (let df := eqKDfK
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  let v0 : Nat → Nat := fun i => ([u0, k0] : List Nat).getD i 0
  obtain ⟨_, _, _, _, _, hEqE, _, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hv0 : v0 0 = u0 := rfl
  have hv1 : v0 1 = k0 := rfl
  have hBu : InBound u0 := H.inBound_down (Nat.le_succ u0) hBuS
  have hBk : InBound k0 := H.inBound_down (Nat.le_succ k0) hBkS
  have hEqC : ∀ Γ, HasTypeB InBound bud env 2 v0 Γ (.const vNameEq [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
    fun Γ => by
      have h0 : HasTypeB InBound bud env 2 v0 Γ (.const vNameEq [.param 1])
          (eqIndTyK.instL [.param 1]) :=
        .constDF hEqE.hcEq rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
          (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
          (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv1] using hokEq)
      simpa [HasTypeB, eqIndTyK, VExpr.instL, VLevel.inst] using h0
  have hReflC : ∀ Γ, HasTypeB InBound bud env 2 v0 Γ (.const vNameEqRefl [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ => by
    have h0 : HasTypeB InBound bud env 2 v0 Γ (.const vNameEqRefl [.param 1])
        (eqReflTyK.instL [.param 1]) :=
      .constDF hEqE.hcRefl rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
        (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
        (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv1] using hokRefl)
    simpa [HasTypeB, eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst] using h0
  have hRecC : ∀ Γ, HasTypeB InBound bud env 2 v0 Γ (.const vNameEq.mkRec [.param 0, .param 1])
      eqRecTyK := fun Γ => by
    have h0 : HasTypeB InBound bud env 2 v0 Γ (.const vNameEq.mkRec [.param 0, .param 1])
        (eqRecTyK.instL [.param 0, .param 1]) :=
      .constDF hEqE.hcRec rfl rfl
        (fun l hl => by
          simp at hl; rcases hl with rfl | rfl; exact Nat.zero_lt_two; exact Nat.one_lt_two)
        (fun l hl => by
          simp at hl; rcases hl with rfl | rfl; exact Nat.zero_lt_two; exact Nat.one_lt_two)
        (.cons (VLevel.equiv_refl _) (.cons (VLevel.equiv_refl _) .nil))
        (by simpa [VLevel.eval, hv0, hv1] using hokRec)
    simpa [HasTypeB, eqRecTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst] using h0
  have hMkEq : ∀ {Γ eA ea eb},
      HasTypeB InBound bud env 2 v0 Γ eA (.sort (.param 1)) →
      HasTypeB InBound bud env 2 v0 Γ ea eA → HasTypeB InBound bud env 2 v0 Γ eb eA →
      HasTypeB InBound bud env 2 v0 Γ (VExpr.apps (.const vNameEq [.param 1]) [eA, ea, eb])
        (.sort .zero) := fun {Γ eA ea eb} hA ha hb => by
    have h1 := IsDefEqB.appDF (hEqC Γ) hA
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add,
      VExpr.liftN_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simp only [VExpr.inst, VExpr.inst_liftN] at h2
    have h3 := IsDefEqB.appDF h2 hb
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
  have hMkRefl : ∀ {Γ eA ea},
      HasTypeB InBound bud env 2 v0 Γ eA (.sort (.param 1)) →
      HasTypeB InBound bud env 2 v0 Γ ea eA →
      HasTypeB InBound bud env 2 v0 Γ (VExpr.apps (.const vNameEqRefl [.param 1]) [eA, ea])
        (VExpr.apps (.const vNameEq [.param 1]) [eA, ea, ea]) := fun {Γ eA ea} hA ha => by
    have h1 := IsDefEqB.appDF (hReflC Γ) hA
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.zero_add, VExpr.liftN_zero,
      ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.zero_add,
      Nat.reduceAdd, VExpr.liftN_zero, VExpr.inst_liftN] using h2
  have hMkRec : ∀ {Γ} {iA ia im imin ib : Nat} {eh : VExpr},
      HasTypeB InBound bud env 2 v0 Γ (.bvar iA) (.sort (.param 1)) →
      HasTypeB InBound bud env 2 v0 Γ (.bvar ia) (.bvar iA) →
      HasTypeB InBound bud env 2 v0 Γ (.bvar im)
        (.forallE (.bvar iA)
          (.forallE (VExpr.apps (.const vNameEq [.param 1])
              [.bvar (iA + 1), .bvar (ia + 1), .bvar 0])
            (.sort (.param 0)))) →
      HasTypeB InBound bud env 2 v0 Γ (.bvar imin)
        (.app (.app (.bvar im) (.bvar ia))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar iA, .bvar ia])) →
      HasTypeB InBound bud env 2 v0 Γ (.bvar ib) (.bvar iA) →
      HasTypeB InBound bud env 2 v0 Γ eh
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar iA, .bvar ia, .bvar ib]) →
      HasTypeB InBound bud env 2 v0 Γ
        (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
          [.bvar iA, .bvar ia, .bvar im, .bvar imin, .bvar ib, eh])
        (.app (.app (.bvar im) (.bvar ib)) eh) :=
      fun {Γ iA ia im imin ib eh} hA ha hm hmin hb hh => by
    have h1 := IsDefEqB.appDF (hRecC Γ) hA
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      Nat.add_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, na_lt0, na_lt1, na_lt2, na_lt3,
      na_eq0, na_eq1, na_eq2, na_eq3, na_sub1,
      ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 hm
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, Nat.add_zero, na_lt0, na_lt1, na_lt2,
      na_eq0, na_eq1, na_eq2, na_sub1,
      ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3 hmin
    simp only [VExpr.inst, Nat.reduceLT,
      Nat.reduceAdd, na_lt0, na_lt1, na_lt2,
      na_eq0, na_eq1, na_eq2, na_sub1, ↓reduceIte] at h4
    have h5 := IsDefEqB.appDF h4 hb
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, Nat.add_zero, na_lt0, na_lt1, na_eq0, na_eq1, na_sub1,
      ↓reduceIte] at h5
    have h6 := IsDefEqB.appDF h5 hh
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      VExpr.liftN_zero, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      Nat.reduceAdd, Nat.add_zero, na_lt0, na_eq0, na_sub1, ↓reduceIte] using h6
  let A0 : VExpr := .sort (.param 1)
  let a0 : VExpr := .bvar 0
  let motA : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
      (.sort (.param 0)))
  let minA : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
  let hA_ty : HasTypeB InBound bud env 2 v0 [] A0 (.sort (.succ (.param 1))) :=
    .sortDF Nat.one_lt_two Nat.one_lt_two (VLevel.equiv_refl _)
      (by simpa [VLevel.eval, hv1] using hBkS)
  have ha_ty : HasTypeB InBound bud env 2 v0 [A0] a0 (.sort (.param 1)) := by
    simpa [HasTypeB, A0, a0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.zero (Γ := []) (A := A0)))
  have hMot_ty : HasTypeB InBound bud env 2 v0 [a0, A0] motA
      (.sort (.imax (.param 1) (.imax .zero (.succ (.param 0))))) := by
    have hA1 : HasTypeB InBound bud env 2 v0 [a0, A0] (.bvar 1) (.sort (.param 1)) := by
      simpa [HasTypeB, A0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.zero (Γ := []) (A := A0))))
    have hA2 : HasTypeB InBound bud env 2 v0 [.bvar 1, a0, A0] (.bvar 2) (.sort (.param 1)) := by
      simpa [HasTypeB, A0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := A0)))))
    have ha1 : HasTypeB InBound bud env 2 v0 [.bvar 1, a0, A0] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, a0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.zero (Γ := [A0]) (A := a0))))
    have hb0 : HasTypeB InBound bud env 2 v0 [.bvar 1, a0, A0] (.bvar 0) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (.zero (Γ := [a0, A0]) (A := .bvar 1)))
    exact .forallEDF hBk (ibImax H H.inBound_zero hBuS) hA1
      (.forallEDF H.inBound_zero (by simpa [VLevel.eval, hv0] using hBuS) (hMkEq hA2 ha1 hb0)
        (.sortDF Nat.zero_lt_two Nat.zero_lt_two (VLevel.equiv_refl _)
          (by simpa [VLevel.eval, hv0] using hBuS)))
  have hMotU : InBound ((VLevel.imax (.param 1) (.imax .zero (.succ (.param 0)))).eval v0) := by
    simp only [VLevel.eval, hv0, hv1]; exact ibImax H hBk (ibImax H H.inBound_zero hBuS)
  have hMin_ty : HasTypeB InBound bud env 2 v0 [motA, a0, A0] minA (.sort (.param 0)) := by
    have hA2 : HasTypeB InBound bud env 2 v0 [motA, a0, A0] (.bvar 2) (.sort (.param 1)) := by
      simpa [HasTypeB, A0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := A0)))))
    have ha1 : HasTypeB InBound bud env 2 v0 [motA, a0, A0] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, a0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.zero (Γ := [A0]) (A := a0))))
    have hm0 : HasTypeB InBound bud env 2 v0 [motA, a0, A0] (.bvar 0)
        (.forallE (.bvar 2)
          (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 0])
            (.sort (.param 0)))) := by
      simpa [HasTypeB, motA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (.zero (Γ := [a0, A0]) (A := motA)))
    have h1 := IsDefEqB.appDF hm0 ha1
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (hMkRefl hA2 ha1)
    simpa [HasTypeB, minA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h2
  have hG4A : HasTypeB InBound bud env 2 v0 [minA, motA, a0, A0] (.bvar 3) (.sort (.param 1)) := by
    simpa [HasTypeB, A0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.succ (.zero (Γ := []) (A := A0))))))
  have hG4a : HasTypeB InBound bud env 2 v0 [minA, motA, a0, A0] (.bvar 2) (.bvar 3) := by
    simpa [HasTypeB, a0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.zero (Γ := [A0]) (A := a0)))))
  have hG4m : HasTypeB InBound bud env 2 v0 [minA, motA, a0, A0] (.bvar 1)
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0])
          (.sort (.param 0)))) := by
    simpa [HasTypeB, motA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.zero (Γ := [a0, A0]) (A := motA))))
  have hG4min : HasTypeB InBound bud env 2 v0 [minA, motA, a0, A0] (.bvar 0)
      (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2])) := by
    simpa [HasTypeB, minA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.zero (Γ := [motA, a0, A0]) (A := minA)))
  let eqAA : VExpr := VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]
  have hEqAA_ty : HasTypeB InBound bud env 2 v0 [minA, motA, a0, A0] eqAA (.sort .zero) :=
    hMkEq hG4A hG4a hG4a
  have hG5A : HasTypeB InBound bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 4)
      (.sort (.param 1)) := by
    simpa [HasTypeB, A0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.succ (.succ (.zero (Γ := []) (A := A0)))))))
  have hG5a : HasTypeB InBound bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 3) (.bvar 4) := by
    simpa [HasTypeB, a0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.succ (.zero (Γ := [A0]) (A := a0))))))
  have hG5m : HasTypeB InBound bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 2)
      (.forallE (.bvar 4)
        (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 5, .bvar 4, .bvar 0])
          (.sort (.param 0)))) := by
    simpa [HasTypeB, motA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.zero (Γ := [a0, A0]) (A := motA)))))
  have hG5min : HasTypeB InBound bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 1)
      (.app (.app (.bvar 2) (.bvar 3))
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 4, .bvar 3])) := by
    simpa [HasTypeB, minA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.zero (Γ := [motA, a0, A0]) (A := minA))))
  have hG5h : HasTypeB InBound bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 0)
      (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 3]) := by
    simpa [HasTypeB, eqAA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
        (.zero (Γ := [minA, motA, a0, A0]) (A := eqAA)))
  refine ⟨⟨fun A b h => ?_, fun A b h => ?_⟩, ⟨fun A b h => ?_, fun A b h => ?_⟩⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty
        (hMkRec hG4A hG4a hG4m hG4min hG4a (hMkRefl hG4A hG4a))))⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty
        (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty hG4min))⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty
        (.lamDF (u := .zero) H.inBound_zero hEqAA_ty (hMkRec hG5A hG5a hG5m hG5min hG5a hG5h))))⟩
  · injection h with hA hb; subst hA; subst hb
    have hMa := IsDefEqB.appDF hG5m hG5a
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN, ↓reduceIte]
      at hMa
    have hPI : IsDefEqB InBound bud env 2 v0 [eqAA, minA, motA, a0, A0]
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 4, .bvar 3]) (.bvar 0)
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 3]) :=
      .proofIrrel (hMkEq hG5A hG5a hG5a) (hMkRefl hG5A hG5a) hG5h
    have hTyEq : IsDefEqB InBound bud env 2 v0 [eqAA, minA, motA, a0, A0]
        (.app (.app (.bvar 2) (.bvar 3))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 4, .bvar 3]))
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) (.sort (.param 0)) := by
      simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
        IsDefEqB.appDF hMa hPI
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty
        (.lamDF (u := .zero) H.inBound_zero hEqAA_ty (.defeq (u := .param 0) hBu hTyEq hG5min))))⟩

include H in
private theorem kissat10_lam_wp {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {k : Nat} (hBkS : InBound (k + 1)) (hokRec : bud.okConst vNameNativeBinWp.mkRec [k]) :
    let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
    let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
    (let df := wpIotaDfK symNat b0Nat b1Nat workCap
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) ∧
    (let df := wpKDfK symNat b0Nat b1Nat workCap
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound bud env df.uvars v0 [A] b B)) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
  obtain ⟨_, _, _, _, _, _, hWpE, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hv0 : v0 0 = k := rfl
  have hBk : InBound k := H.inBound_down (Nat.le_succ k) hBkS
  have hStr : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokStr
  have hBA : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ
      (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokBA
  have hU64 : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokU
  have hCtor : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameNativeBinWpCtor [])
      (wpCtorTyK symNat b0Nat b1Nat workCap) := fun Γ => by
    simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
      (IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (Γ := Γ) (ls1 := []) (ls2 := []) hWpE.hcCtor rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokWpCtor)
  have hRecC : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ (.const vNameNativeBinWp.mkRec [.param 0])
      (wpRecTyK symNat b0Nat b1Nat workCap) := fun Γ => by
    have h0 : HasTypeB InBound bud env 1 v0 Γ (.const vNameNativeBinWp.mkRec [.param 0])
        ((wpRecTyK symNat b0Nat b1Nat workCap).instL [.param 0]) :=
      .constDF hWpE.hcRec rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
        (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
        (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv0] using hokRec)
    simpa [HasTypeB, wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using h0
  have hMot : HasTypeB InBound bud env 1 v0 [] wpMotTyK
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))))) := by
    have hb3 : HasTypeB InBound bud env 1 v0
        [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
         .const vNameString []] (.bvar 3) (.const vNameString []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
    have hb2 : HasTypeB InBound bud env 1 v0
        [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
         .const vNameString []] (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.zero (Γ := [.const vNameString []]) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound bud env 1 v0
        [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
         .const vNameString []] (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
            (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound bud env 1 v0
        [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
         .const vNameString []] (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []])
            (A := .const vNameUInt64W [])))
    have hI0 := ibImax H H.inBound_zero hBkS
    have hI1 := ibImax H H.inBound_one hI0
    have hI2 := ibImax H H.inBound_one hI1
    have hI3 := ibImax H H.inBound_one hI2
    exact .forallEDF H.inBound_one hI3 (hStr _)
      (.forallEDF H.inBound_one hI2 (hBA _)
        (.forallEDF H.inBound_one hI1 (hBA _)
          (.forallEDF H.inBound_one hI0 (hU64 _)
            (.forallEDF H.inBound_zero (by simpa [VLevel.eval, hv0] using hBkS)
              (hasTypeB_wpApp bud hB hb3 hb2 hb1 hb0)
              (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
                (by simpa [VLevel.eval, hv0] using hBkS))))))
  have hMotU : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ (.param 0))))))).eval v0) := by
    simp only [VLevel.eval, hv0]
    exact ibImax H H.inBound_one (ibImax H H.inBound_one
      (ibImax H H.inBound_one (ibImax H H.inBound_one
        (ibImax H H.inBound_zero hBkS))))
  have hMotApp : ∀ {Γ im ep},
      HasTypeB InBound bud env 1 v0 Γ (.bvar im) wpMotTyK →
      HasTypeB InBound bud env 1 v0 Γ ep (wpCtorTyK symNat b0Nat b1Nat workCap) →
      HasTypeB InBound bud env 1 v0 Γ
        (VExpr.apps (.bvar im)
          [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, ep])
        (.sort (.param 0)) := fun {Γ im ep} hm hp => by
    have h1 := IsDefEqB.appDF hm (hasTypeB_vSymExpr bud hB Γ symNat)
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (hasTypeB_vBAExpr bud hB Γ b0Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 (hasTypeB_vBAExpr bud hB Γ b1Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3
      (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env 1 v0 hWpE Γ workCap))
    simp only [VExpr.inst, Nat.lt_irrefl,
      vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
      ↓reduceIte] at h4
    have h5 := IsDefEqB.appDF h4
      (by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hp)
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hRecApp : ∀ {Γ im imin ep},
      HasTypeB InBound bud env 1 v0 Γ (.bvar im) wpMotTyK →
      HasTypeB InBound bud env 1 v0 Γ (.bvar imin)
        (VExpr.apps (.bvar im)
          [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
           .const vNameNativeBinWpCtor []]) →
      HasTypeB InBound bud env 1 v0 Γ ep (wpCtorTyK symNat b0Nat b1Nat workCap) →
      HasTypeB InBound bud env 1 v0 Γ
        (VExpr.apps (.const vNameNativeBinWp.mkRec [.param 0])
          [.bvar im, .bvar imin, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat,
           trNatLit workCap, ep])
        (VExpr.apps (.bvar im)
          [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, ep]) :=
    fun {Γ im imin ep} hm hmin hp => by
      have h1 := IsDefEqB.appDF (hRecC Γ) hm
      simp only [wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst,
        VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
        Nat.reduceAdd, Nat.add_zero, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, ↓reduceIte] at h1
      have h2 := IsDefEqB.appDF h1
        (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hmin)
      simp only [VExpr.inst, Nat.reduceLT,
        Nat.reduceAdd, na_lt5, na_eq5, na_sub5,
        ↓reduceIte, Nat.add_assoc] at h2
      have h3 := IsDefEqB.appDF h2 (hasTypeB_vSymExpr bud hB Γ symNat)
      simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
        Nat.reduceAdd, na_lt4, na_eq4, na_sub4,
        vSymExpr_liftN, ↓reduceIte] at h3
      have h4 := IsDefEqB.appDF h3 (hasTypeB_vBAExpr bud hB Γ b0Nat)
      simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
        Nat.reduceAdd, na_lt3, na_eq3, na_sub3,
        vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h4
      have h5 := IsDefEqB.appDF h4 (hasTypeB_vBAExpr bud hB Γ b1Nat)
      simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
        Nat.reduceAdd, na_lt2, na_eq2, na_sub2,
        vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h5
      have h6 := IsDefEqB.appDF h5
        (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env 1 v0 hWpE Γ workCap))
      simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
        Nat.reduceAdd, na_lt1, na_eq1, na_sub1,
        vSymExpr_inst, vBAExpr_inst, trNatLit_liftN, ↓reduceIte] at h6
      have h7 := IsDefEqB.appDF h6
        (by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hp)
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
        VExpr.liftN_zero, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
        Nat.reduceAdd, Nat.add_zero, na_lt0, na_eq0, na_sub1, vSymExpr_inst, vBAExpr_inst,
        trNatLit_inst, ↓reduceIte] using h7
  let minA : VExpr := wpMinorTyK symNat b0Nat b1Nat workCap
  let wpA : VExpr := wpCtorTyK symNat b0Nat b1Nat workCap
  have hG1m : HasTypeB InBound bud env 1 v0 [wpMotTyK] (.bvar 0) wpMotTyK := by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := []) (A := wpMotTyK)))
  have hMin_ty : HasTypeB InBound bud env 1 v0 [wpMotTyK] minA (.sort (.param 0)) :=
    hMotApp hG1m (hCtor _)
  have hG2m : HasTypeB InBound bud env 1 v0 [minA, wpMotTyK] (.bvar 1) wpMotTyK := by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.zero (Γ := []) (A := wpMotTyK))))
  have hG2min : HasTypeB InBound bud env 1 v0 [minA, wpMotTyK] (.bvar 0)
      (VExpr.apps (.bvar 1) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []]) := by
    simpa [HasTypeB, minA, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
      vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := [wpMotTyK]) (A := minA)))
  have hWpA_ty : ∀ Γ, HasTypeB InBound bud env 1 v0 Γ wpA (.sort .zero) := fun Γ =>
    hasTypeB_wpApp bud hB (hasTypeB_vSymExpr bud hB Γ symNat) (hasTypeB_vBAExpr bud hB Γ b0Nat)
      (hasTypeB_vBAExpr bud hB Γ b1Nat)
      (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env 1 v0 hWpE Γ workCap))
  have hG3m : HasTypeB InBound bud env 1 v0 [wpA, minA, wpMotTyK] (.bvar 2) wpMotTyK := by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.succ (.zero (Γ := []) (A := wpMotTyK)))))
  have hG3min : HasTypeB InBound bud env 1 v0 [wpA, minA, wpMotTyK] (.bvar 1)
      (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []]) := by
    simpa [HasTypeB, minA, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
      vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.zero (Γ := [wpMotTyK]) (A := minA))))
  have hG3p : HasTypeB InBound bud env 1 v0 [wpA, minA, wpMotTyK] (.bvar 0) wpA := by
    simpa [HasTypeB, wpA, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
      vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := [minA, wpMotTyK]) (A := wpA)))
  let uMot : VLevel := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ (.param 0))))))
  have huMotWF : uMot.WF 1 := ⟨trivial, trivial, trivial, trivial, trivial, Nat.zero_lt_one⟩
  refine ⟨⟨fun A b h => ?_, fun A b h => ?_⟩, ⟨fun A b h => ?_, fun A b h => ?_⟩⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot,
      .lamDF (u := .param 0) hBk hMin_ty (hRecApp hG2m hG2min (hCtor _))⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot,
      .lamDF (u := .param 0) hBk hMin_ty hG2min⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot,
      .lamDF (u := .param 0) hBk hMin_ty
        (.lamDF (u := .zero) H.inBound_zero (hWpA_ty _) (hRecApp hG3m hG3min hG3p))⟩
  · injection h with hA hb; subst hA; subst hb
    have h1 := IsDefEqB.appDF hG3m (hasTypeB_vSymExpr bud hB _ symNat)
    simp only [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (hasTypeB_vBAExpr bud hB _ b0Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 (hasTypeB_vBAExpr bud hB _ b1Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3
      (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env 1 v0 hWpE _ workCap))
    simp only [VExpr.inst, Nat.lt_irrefl,
      vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
      ↓reduceIte] at h4
    have hPI : IsDefEqB InBound bud env 1 v0 [wpA, minA, wpMotTyK]
        (.const vNameNativeBinWpCtor []) (.bvar 0) wpA :=
      .proofIrrel (hWpA_ty _) (hCtor _) hG3p
    have hTyEq : IsDefEqB InBound bud env 1 v0 [wpA, minA, wpMotTyK]
        (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .const vNameNativeBinWpCtor []])
        (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .bvar 0]) (.sort (.param 0)) := by
      simpa [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
        IsDefEqB.appDF h4 hPI
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot,
      .lamDF (u := .param 0) hBk hMin_ty
        (.lamDF (u := .zero) H.inBound_zero (hWpA_ty _) (.defeq (u := .param 0) hBk hTyEq hG3min))⟩

include H in
private theorem kissat10_lam_defns {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret) :
    let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    (∀ A b, (vEvalBinDf ret).rhs = .lam A b → ∃ u B, u.WF 0 ∧ InBound (u.eval v0) ∧
      (vEvalBinDf ret).type = .forallE A B ∧ HasTypeB InBound bud env 0 v0 [] A (.sort u) ∧
      HasTypeB InBound bud env 0 v0 [A] b B) ∧
    (∀ A b, (vBvSolveDf symNat).rhs = .lam A b → ∃ u B, u.WF 0 ∧ InBound (u.eval v0) ∧
      (vBvSolveDf symNat).type = .forallE A B ∧ HasTypeB InBound bud env 0 v0 [] A (.sort u) ∧
      HasTypeB InBound bud env 0 v0 [A] b B) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
  obtain ⟨_, _, _, _, _, _, hWpE, hcEv, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hStr : ∀ Γ, HasTypeB InBound bud env 0 v0 Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokStr
  have hBA : ∀ Γ, HasTypeB InBound bud env 0 v0 Γ
      (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokBA
  have hU64 : ∀ Γ, HasTypeB InBound bud env 0 v0 Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokU
  refine ⟨fun A b h => ?_, fun A b h => ?_⟩
  · simp only [vEvalBinDf, vEvalBinVal] at h; injection h with hA hb; subst hA; subst hb
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameString []]
    have hb3 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 3) (.const vNameString []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
    have hb2 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.succ (.zero (Γ := [.const vNameString []]) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
            (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []])
            (A := .const vNameUInt64W [])))
    exact ⟨.succ .zero, _, trivial, H.inBound_one, rfl, hStr _,
      .lamDF (u := .succ .zero) H.inBound_one (hBA _)
        (.lamDF (u := .succ .zero) H.inBound_one (hBA _)
          (.lamDF (u := .succ .zero) H.inBound_one (hU64 _)
            (.lamDF (u := .zero) H.inBound_zero (hasTypeB_wpApp bud hB hb3 hb2 hb1 hb0)
              (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env 0 v0 hWpE _ ret)))))⟩
  · simp only [vBvSolveDf, vBvSolveVal] at h; injection h with hA hb; subst hA; subst hb
    let Γ3 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray []]
    have hb2 : HasTypeB InBound bud env 0 v0 Γ3 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound bud env 0 v0 Γ3 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.zero (Γ := [.const vNameByteArray []]) (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound bud env 0 v0 Γ3 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray []])
            (A := .const vNameUInt64W [])))
    let wp3 : VExpr := VExpr.apps (.const vNameNativeBinWp [])
      [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0]
    have hWp3 : HasTypeB InBound bud env 0 v0 Γ3 wp3 (.sort .zero) :=
      hasTypeB_wpApp bud hB (hasTypeB_vSymExpr bud hB Γ3 symNat) hb2 hb1 hb0
    let Γ4 := wp3 :: Γ3
    have hEv : HasTypeB InBound bud env 0 v0 Γ4 (.const vNameEvalNativeBinRc []) vEvalBinTy :=
      .constDF hcEv rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokEv
    have hg3 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 3) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameByteArray []))))))
    have hg2 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.succ (.zero (Γ := [.const vNameByteArray []]) (A := .const vNameByteArray [])))))
    have hg1 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 1) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray []])
            (A := .const vNameUInt64W []))))
    have hg0 : HasTypeB InBound bud env 0 v0 Γ4 (.bvar 0)
        (VExpr.apps (.const vNameNativeBinWp []) [vSymExpr symNat, .bvar 3, .bvar 2, .bvar 1]) := by
      simpa [HasTypeB, Γ4, wp3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
        Nat.zero_le, vSymExpr_liftN, ↓reduceIte] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := Γ3) (A := wp3)))
    have h1 := IsDefEqB.appDF hEv (hasTypeB_vSymExpr bud hB Γ4 symNat)
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 hg3
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 hg2
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, Nat.reduceAdd, vSymExpr_inst, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3 hg1
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, Nat.reduceAdd, vSymExpr_inst, ↓reduceIte] at h4
    have h5 := IsDefEqB.appDF h4
      (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hg0)
    simp only [VExpr.inst] at h5
    exact ⟨.succ .zero, _, trivial, H.inBound_one, rfl, hBA _,
      .lamDF (u := .succ .zero) H.inBound_one (hBA _)
        (.lamDF (u := .succ .zero) H.inBound_one (hU64 _)
          (.lamDF (u := .zero) H.inBound_zero hWp3 h5))⟩

/-! ## 3. Constant-Type Level-Equiv Congruence (`const_ty_equiv`, All 22 Constants) -/

include H in
private theorem kissat10_const_ty_equiv_struct1 {env : Spec.VEnv} {tyNm ctorNm : VName}
    (hE : GStruct1Env bud env tyNm ctorNm) {U : Nat} {v : Nat → Nat} {l1 l2 : VLevel}
    (hw1 : l1.WF U) (hw2 : l2.WF U) (hle : l1.Equiv l2) (hBlS : InBound (l1.eval v + 1)) :
    ∃ u, InBound (u.eval v) ∧
      IsDefEqB InBound bud env U v []
        ((struct1RecTyK tyNm ctorNm).instL [l1]) ((struct1RecTyK tyNm ctorNm).instL [l2])
        (.sort u) := by
  have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
  have hNTy : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokN
  have hTTy : ∀ Γ, HasTypeB InBound bud env U v Γ (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokT
  have hCTy : ∀ Γ, HasTypeB InBound bud env U v Γ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ => .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  let mot1 : VExpr := .forallE (.const tyNm []) (.sort l1)
  let mot2 : VExpr := .forallE (.const tyNm []) (.sort l2)
  let min1 : VExpr := .forallE (.const vNameNat [])
    (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))
  have hMot : IsDefEqB InBound bud env U v [] mot1 mot2
      (.sort (.imax (.succ .zero) (.succ l1))) :=
    .forallEDF H.inBound_one hBlS (hTTy []) (.sortDF hw1 hw2 hle hBlS)
  have hMotU : InBound ((VLevel.imax (.succ .zero) (.succ l1)).eval v) :=
    inBound_imax H (hB1 H v) (show InBound ((VLevel.succ l1).eval v) from hBlS)
  have hMin : IsDefEqB InBound bud env U v [mot1] min1 min1 (.sort (.imax (.succ .zero) l1)) := by
    have hm1 : HasTypeB InBound bud env U v [.const vNameNat [], mot1] (.bvar 1) mot1 := by
      simpa [HasTypeB, mot1, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := mot1))))
    have hn0 : HasTypeB InBound bud env U v [.const vNameNat [], mot1] (.bvar 0)
        (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [mot1]) (A := .const vNameNat [])))
    have hc0 : HasTypeB InBound bud env U v [.const vNameNat [], mot1]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _) hn0
    exact .forallEDF H.inBound_one hBl (hNTy _)
      (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1 hc0)
  have hMinU : InBound ((VLevel.imax (.succ .zero) l1).eval v) := inBound_imax H (hB1 H v) hBl
  have hBody : IsDefEqB InBound bud env U v [min1, mot1]
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))
      (.sort (.imax (.succ .zero) l1)) := by
    have hm2 : HasTypeB InBound bud env U v [.const tyNm [], min1, mot1] (.bvar 2) mot1 := by
      simpa [HasTypeB, mot1, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := mot1)))))
    have ht0 : HasTypeB InBound bud env U v [.const tyNm [], min1, mot1] (.bvar 0)
        (.const tyNm []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [min1, mot1]) (A := .const tyNm [])))
    exact .forallEDF H.inBound_one hBl (hTTy _)
      (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm2 ht0)
  refine ⟨_, inBound_imax H hMotU (inBound_imax H hMinU hMinU), ?_⟩
  simpa [struct1RecTyK, VExpr.instL, VLevel.inst] using
    IsDefEqB.forallEDF hMotU (inBound_imax H hMinU hMinU) hMot
      (.forallEDF hMinU hMinU hMin hBody)

include H in
private theorem kissat10_const_ty_equiv_eqRec {symNat b0Nat b1Nat workCap ret U : Nat}
    {v : Nat → Nat} (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {u1 u2 l1 l2 : VLevel} (hwu1 : u1.WF U) (hwu2 : u2.WF U) (hwl1 : l1.WF U) (hwl2 : l2.WF U)
    (hue : u1.Equiv u2) (hle : l1.Equiv l2)
    (hBuS : InBound (u1.eval v + 1)) (hBlS : InBound (l1.eval v + 1))
    (hokEq : bud.okConst vNameEq [l1.eval v]) (hokRefl : bud.okConst vNameEqRefl [l1.eval v]) :
    ∃ u, InBound (u.eval v) ∧
      IsDefEqB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v []
        (eqRecTyK.instL [u1, l1]) (eqRecTyK.instL [u2, l2]) (.sort u) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  obtain ⟨_, _, _, _, _, hEqE, _, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hBu : InBound (u1.eval v) := H.inBound_down (Nat.le_succ _) hBuS
  have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
  have hEqDF : ∀ Γ, IsDefEqB InBound bud env U v Γ (.const vNameEq [l1]) (.const vNameEq [l2])
      (.forallE (.sort l1) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := fun Γ => by
    have h0 : IsDefEqB InBound bud env U v Γ (.const vNameEq [l1]) (.const vNameEq [l2])
        (eqIndTyK.instL [l1]) :=
      .constDF hEqE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hwl1)
        (fun _ h => by simp at h; exact h ▸ hwl2) (.cons hle .nil) (by simpa using hokEq)
    simpa [eqIndTyK, VExpr.instL, VLevel.inst] using h0
  have hReflDF : ∀ Γ, IsDefEqB InBound bud env U v Γ
      (.const vNameEqRefl [l1]) (.const vNameEqRefl [l2])
      (.forallE (.sort l1) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [l1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ => by
    have h0 : IsDefEqB InBound bud env U v Γ
        (.const vNameEqRefl [l1]) (.const vNameEqRefl [l2]) (eqReflTyK.instL [l1]) :=
      .constDF hEqE.hcRefl rfl rfl (fun _ h => by simp at h; exact h ▸ hwl1)
        (fun _ h => by simp at h; exact h ▸ hwl2) (.cons hle .nil) (by simpa using hokRefl)
    simpa [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
      using h0
  have hMkEqDF : ∀ {Γ eA ea eb},
      HasTypeB InBound bud env U v Γ eA (.sort l1) →
      HasTypeB InBound bud env U v Γ ea eA → HasTypeB InBound bud env U v Γ eb eA →
      IsDefEqB InBound bud env U v Γ (VExpr.apps (.const vNameEq [l1]) [eA, ea, eb])
        (VExpr.apps (.const vNameEq [l2]) [eA, ea, eb]) (.sort .zero) :=
      fun {Γ eA ea eb} hA ha hb => by
    have h1 := IsDefEqB.appDF (hEqDF Γ) hA
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add,
      VExpr.liftN_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simp only [VExpr.inst, VExpr.inst_liftN] at h2
    have h3 := IsDefEqB.appDF h2 hb
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
  have hMkReflDF : ∀ {Γ eA ea},
      HasTypeB InBound bud env U v Γ eA (.sort l1) → HasTypeB InBound bud env U v Γ ea eA →
      IsDefEqB InBound bud env U v Γ (VExpr.apps (.const vNameEqRefl [l1]) [eA, ea])
        (VExpr.apps (.const vNameEqRefl [l2]) [eA, ea])
        (VExpr.apps (.const vNameEq [l1]) [eA, ea, ea]) := fun {Γ eA ea} hA ha => by
    have h1 := IsDefEqB.appDF (hReflDF Γ) hA
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.zero_add, VExpr.liftN_zero,
      ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.zero_add, Nat.reduceAdd,
      VExpr.liftN_zero, VExpr.inst_liftN] using h2
  let mot1 : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u1))
  let mot2 : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [l2]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u2))
  let min1 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [l1]) [.bvar 2, .bvar 1])
  let min2 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [l2]) [.bvar 2, .bvar 1])
  have hA_df : IsDefEqB InBound bud env U v [] (.sort l1) (.sort l2) (.sort (.succ l1)) :=
    .sortDF hwl1 hwl2 hle hBlS
  have ha_df : HasTypeB InBound bud env U v [.sort l1] (.bvar 0) (.sort l1) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.zero (Γ := []) (A := .sort l1)))
  have hMot_df : IsDefEqB InBound bud env U v [.bvar 0, .sort l1] mot1 mot2
      (.sort (.imax l1 (.imax .zero (.succ u1)))) := by
    have hA1 : HasTypeB InBound bud env U v [.bvar 0, .sort l1] (.bvar 1) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := .sort l1))))
    have hA2 : HasTypeB InBound bud env U v [.bvar 1, .bvar 0, .sort l1] (.bvar 2) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := .sort l1)))))
    have ha1 : HasTypeB InBound bud env U v [.bvar 1, .bvar 0, .sort l1] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.sort l1]) (A := .bvar 0))))
    have hb0 : HasTypeB InBound bud env U v [.bvar 1, .bvar 0, .sort l1] (.bvar 0) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.bvar 0, .sort l1]) (A := .bvar 1)))
    exact .forallEDF hBl (ibImax H H.inBound_zero hBuS) hA1
      (.forallEDF H.inBound_zero hBuS (hMkEqDF hA2 ha1 hb0) (.sortDF hwu1 hwu2 hue hBuS))
  have hMotU : InBound ((VLevel.imax l1 (.imax .zero (.succ u1))).eval v) :=
    ibImax H hBl (ibImax H H.inBound_zero hBuS)
  have hMin_df : IsDefEqB InBound bud env U v [mot1, .bvar 0, .sort l1] min1 min2 (.sort u1) := by
    have hA2 : HasTypeB InBound bud env U v [mot1, .bvar 0, .sort l1] (.bvar 2) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := .sort l1)))))
    have ha1 : HasTypeB InBound bud env U v [mot1, .bvar 0, .sort l1] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.sort l1]) (A := .bvar 0))))
    have hm0 : HasTypeB InBound bud env U v [mot1, .bvar 0, .sort l1] (.bvar 0)
        (.forallE (.bvar 2)
          (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 3, .bvar 2, .bvar 0])
            (.sort u1))) := by
      simpa [HasTypeB, mot1, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.bvar 0, .sort l1]) (A := mot1)))
    have h1 := IsDefEqB.appDF hm0 ha1
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN, ↓reduceIte]
      at h1
    simpa [min1, min2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
      IsDefEqB.appDF h1 (hMkReflDF hA2 ha1)
  have hTail : IsDefEqB InBound bud env U v [min1, mot1, .bvar 0, .sort l1]
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 4, .bvar 3, .bvar 0])
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [l2]) [.bvar 4, .bvar 3, .bvar 0])
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
      (.sort (.imax l1 (.imax .zero u1))) := by
    have hA3 : HasTypeB InBound bud env U v [min1, mot1, .bvar 0, .sort l1]
        (.bvar 3) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .sort l1))))))
    let Γ5 := .bvar 3 :: min1 :: mot1 :: .bvar 0 :: [.sort l1]
    have hA4 : HasTypeB InBound bud env U v Γ5 (.bvar 4) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.succ (.zero (Γ := []) (A := .sort l1)))))))
    have ha3 : HasTypeB InBound bud env U v Γ5 (.bvar 3) (.bvar 4) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := [.sort l1]) (A := .bvar 0))))))
    have hb0 : HasTypeB InBound bud env U v Γ5 (.bvar 0) (.bvar 4) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [min1, mot1, .bvar 0, .sort l1]) (A := .bvar 3)))
    let eq5 : VExpr := VExpr.apps (.const vNameEq [l1]) [.bvar 4, .bvar 3, .bvar 0]
    let Γ6 := eq5 :: Γ5
    have hm3 : HasTypeB InBound bud env U v Γ6 (.bvar 3)
        (.forallE (.bvar 5)
          (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 6, .bvar 5, .bvar 0])
            (.sort u1))) := by
      have h0 : HasTypeB InBound bud env U v Γ6 (.bvar 3)
          ((((mot1.liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0) :=
        IsDefEqB.bvar (.succ (.succ (.succ .zero)))
      simpa [HasTypeB, mot1, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using h0
    have hb1 : HasTypeB InBound bud env U v Γ6 (.bvar 1) (.bvar 5) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [min1, mot1, .bvar 0, .sort l1]) (A := .bvar 3))))
    have hh0 : HasTypeB InBound bud env U v Γ6 (.bvar 0)
        (VExpr.apps (.const vNameEq [l1]) [.bvar 5, .bvar 4, .bvar 1]) := by
      have h0 : HasTypeB InBound bud env U v Γ6 (.bvar 0) (eq5.liftN 1 0) :=
        IsDefEqB.bvar .zero
      simpa [HasTypeB, eq5, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using h0
    have h1 := IsDefEqB.appDF hm3 hb1
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
      ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1
      (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hh0)
    simp only [VExpr.inst] at h2
    exact .forallEDF hBl (inBound_imax H (hB0 H v) hBu) hA3
      (.forallEDF (hB0 H v) hBu (hMkEqDF hA4 ha3 hb0) h2)
  have hT1 := inBound_imax H hBl (inBound_imax H (hB0 H v) hBu)
  have hT2 := inBound_imax H hBu hT1
  have hT3 := inBound_imax H hMotU hT2
  have hT4 := inBound_imax H hBl hT3
  have hBlS' : InBound ((VLevel.succ l1).eval v) := hBlS
  refine ⟨_, inBound_imax H hBlS' hT4, ?_⟩
  simpa [eqRecTyK, mot1, mot2, min1, min2, VExpr.apps, List.foldl_cons, List.foldl_nil,
    VExpr.instL, VLevel.inst, List.getD_cons_zero, List.getD_cons_succ] using
    IsDefEqB.forallEDF hBlS' hT4 hA_df
      (.forallEDF hBl hT3 ha_df (.forallEDF hMotU hT2 hMot_df (.forallEDF hBu hT1 hMin_df hTail)))

include H in
private theorem kissat10_const_ty_equiv_wpRec {symNat b0Nat b1Nat workCap ret U : Nat}
    {v : Nat → Nat} (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (hle : l1.Equiv l2)
    (hBlS : InBound (l1.eval v + 1)) :
    ∃ u, InBound (u.eval v) ∧
      IsDefEqB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v []
        ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l1])
        ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l2]) (.sort u) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  obtain ⟨_, _, _, _, _, _, hWpE, _, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
  have hStr : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokStr
  have hBA : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokBA
  have hU64 : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokU
  have hCtor : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNativeBinWpCtor [])
      (wpCtorTyK symNat b0Nat b1Nat workCap) := fun Γ => by
    simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
      (IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ) (ls1 := []) (ls2 := []) hWpE.hcCtor rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokWpCtor)
  let mot1 : VExpr := wpMotTyK.instL [l1]
  let mot2 : VExpr := wpMotTyK.instL [l2]
  let min1 : VExpr := wpMinorTyK symNat b0Nat b1Nat workCap
  have hMot : IsDefEqB InBound bud env U v [] mot1 mot2
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ l1))))))) := by
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameString []]
    have hb3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) (.const vNameString []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
    have hb2 : HasTypeB InBound bud env U v Γ4 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := [.const vNameString []]) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound bud env U v Γ4 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
            (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound bud env U v Γ4 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []])
            (A := .const vNameUInt64W [])))
    have hBlS' : InBound ((VLevel.succ l1).eval v) := hBlS
    have hI0 := inBound_imax H (hB0 H v) hBlS'
    have hI1 := inBound_imax H (hB1 H v) hI0
    have hI2 := inBound_imax H (hB1 H v) hI1
    have hI3 := inBound_imax H (hB1 H v) hI2
    simpa [mot1, mot2, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst] using
      IsDefEqB.forallEDF (hB1 H v) hI3 (hStr _)
        (.forallEDF (hB1 H v) hI2 (hBA _)
          (.forallEDF (hB1 H v) hI1 (hBA _)
            (.forallEDF (hB1 H v) hI0 (hU64 _)
              (.forallEDF (hB0 H v) hBlS' (hasTypeB_wpApp bud hB hb3 hb2 hb1 hb0)
                (.sortDF hw1 hw2 hle hBlS')))))
  have hMotU : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l1)))))).eval v) :=
    inBound_imax H (hB1 H v) (inBound_imax H (hB1 H v)
      (inBound_imax H (hB1 H v) (inBound_imax H (hB1 H v)
        (inBound_imax H (hB0 H v) (show InBound ((VLevel.succ l1).eval v) from hBlS)))))
  have hMin : HasTypeB InBound bud env U v [mot1] min1 (.sort l1) := by
    have hm0 : HasTypeB InBound bud env U v [mot1] (.bvar 0) mot1 := by
      have h0 := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.zero (Γ := []) (A := mot1))
      have hLift : mot1.liftN 1 0 = mot1 := by
        simp [mot1, wpMotTyK, VExpr.apps, VExpr.instL, VExpr.liftN]
      simpa [HasTypeB, hLift] using h0
    have h1 := IsDefEqB.appDF hm0 (hasTypeB_vSymExpr bud hB _ symNat)
    simp only [mot1, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (hasTypeB_vBAExpr bud hB _ b0Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 (hasTypeB_vBAExpr bud hB _ b1Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3
      (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env U v hWpE _ workCap))
    simp only [VExpr.inst, Nat.lt_irrefl,
      vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
      ↓reduceIte] at h4
    simpa [HasTypeB, mot1, wpMotTyK, min1, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, VExpr.inst, List.getD_cons_zero] using IsDefEqB.appDF h4
        (by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hCtor _)
  let Γ6 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
    .const vNameByteArray [],
    .const vNameString [], min1, mot1]
  have hb3 : HasTypeB InBound bud env U v Γ6 (.bvar 3) (.const vNameString []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.succ (.zero (Γ := [min1, mot1]) (A := .const vNameString []))))))
  have hb2 : HasTypeB InBound bud env U v Γ6 (.bvar 2) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.zero (Γ := [.const vNameString [], min1, mot1])
          (A := .const vNameByteArray [])))))
  have hb1 : HasTypeB InBound bud env U v Γ6 (.bvar 1) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString [], min1, mot1])
          (A := .const vNameByteArray []))))
  have hb0 : HasTypeB InBound bud env U v Γ6 (.bvar 0) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString [],
          min1, mot1]) (A := .const vNameUInt64W [])))
  let wp6 : VExpr := VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let Γ7 := wp6 :: Γ6
  have hm6 : HasTypeB InBound bud env U v Γ7 (.bvar 6) mot1 := by
    have h0 : HasTypeB InBound bud env U v Γ7 (.bvar 6)
        (((((((mot1.liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0) :=
      IsDefEqB.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    simpa [HasTypeB, mot1, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, VExpr.liftN] using h0
  have hg4 : HasTypeB InBound bud env U v Γ7 (.bvar 4) (.const vNameString []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.succ (.succ (.zero (Γ := [min1, mot1]) (A := .const vNameString [])))))))
  have hg3 : HasTypeB InBound bud env U v Γ7 (.bvar 3) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.succ (.zero (Γ := [.const vNameString [], min1, mot1])
          (A := .const vNameByteArray []))))))
  have hg2 : HasTypeB InBound bud env U v Γ7 (.bvar 2) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString [], min1, mot1])
          (A := .const vNameByteArray [])))))
  have hg1 : HasTypeB InBound bud env U v Γ7 (.bvar 1) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [],
          .const vNameString [], min1, mot1]) (A := .const vNameUInt64W []))))
  have hg0 : HasTypeB InBound bud env U v Γ7 (.bvar 0)
      (VExpr.apps (.const vNameNativeBinWp []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1]) := by
    have h0 : HasTypeB InBound bud env U v Γ7 (.bvar 0) (wp6.liftN 1 0) :=
      IsDefEqB.bvar .zero
    simpa [HasTypeB, wp6, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using h0
  have h1 := IsDefEqB.appDF hm6 hg4
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
    VLevel.inst, VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
    Nat.reduceAdd, ↓reduceIte] at h1
  have h2 := IsDefEqB.appDF h1 hg3
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, ↓reduceIte] at h2
  have h3 := IsDefEqB.appDF h2 hg2
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, ↓reduceIte] at h3
  have h4 := IsDefEqB.appDF h3 hg1
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, ↓reduceIte] at h4
  have h5 := IsDefEqB.appDF h4
    (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hg0)
  simp only [VExpr.inst] at h5
  have hJ0 := inBound_imax H (hB0 H v) hBl
  have hJ1 := inBound_imax H (hB1 H v) hJ0
  have hJ2 := inBound_imax H (hB1 H v) hJ1
  have hJ3 := inBound_imax H (hB1 H v) hJ2
  have hJ4 := inBound_imax H (hB1 H v) hJ3
  have hJ5 := inBound_imax H hBl hJ4
  refine ⟨_, inBound_imax H hMotU hJ5, ?_⟩
  simpa [wpRecTyK, wpMotTyK, wpMinorTyK, mot1, mot2, min1, VExpr.apps, List.foldl_cons,
    List.foldl_nil, VExpr.instL, VLevel.inst, List.getD_cons_zero, vSymExpr_instL, vBAExpr_instL,
    trNatLit_instL] using
    IsDefEqB.forallEDF hMotU hJ5 hMot
      (.forallEDF hBl hJ4 hMin
        (.forallEDF (hB1 H v) hJ3 (hStr _)
          (.forallEDF (hB1 H v) hJ2 (hBA _)
            (.forallEDF (hB1 H v) hJ1 (hBA _)
              (.forallEDF (hB1 H v) hJ0 (hU64 _)
                (.forallEDF (hB0 H v) hBl (hasTypeB_wpApp bud hB hb3 hb2 hb1 hb0) h5))))))

include H in
private theorem kissat10_const_ty_equiv {symNat b0Nat b1Nat workCap ret U : Nat} {v : Nat → Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret)
    {c : VName} {ci : VConstant} {ls1 ls2 : List VLevel}
    (hc : (envKissat10Param symNat b0Nat b1Nat workCap ret ret).constants c = some ci)
    (hl1 : ls1.length = ci.uvars) (hl2 : ls2.length = ci.uvars)
    (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U)
    (heq : VLevel.ListEquiv ls1 ls2) (hok : bud.okConst c (ls1.map (VLevel.eval v))) :
    ∃ u, InBound (u.eval v) ∧
      IsDefEqB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) U v []
        (ci.type.instL ls1) (ci.type.instL ls2) (.sort u) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  obtain ⟨hcF, _, _, _, _, hEqE, hWpE, hcEv, _, _, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hF : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameFalse []) (.sort .zero) :=
    fun _ => .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokF
  have hN : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokN
  have hZ : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .constDF hWpE.hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokZ
  have hS : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .constDF hWpE.hStr.hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokS
  have hStr : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokStr
  have hBA : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hB.hokBA
  have hU64 : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokU
  rcases envKissat10Param_const_cases hc with
    ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ |
    ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ |
    ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ |
    ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩ | ⟨rfl, hci⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hEq1 : HasTypeB InBound bud env U v [] (.const vNameEq [.succ .zero])
        (.forallE (.sort (.succ .zero))
          (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
      have h0 : HasTypeB InBound bud env U v [] (.const vNameEq [.succ .zero])
          (eqIndTyK.instL [.succ .zero]) :=
        .constDF hEqE.hcEq rfl rfl (fun _ h => by simp at h; subst h; trivial)
          (fun _ h => by simp at h; subst h; trivial) (.cons (VLevel.equiv_refl _) .nil)
          (by simpa [VLevel.eval] using hB.hokEq1)
      simpa [HasTypeB, eqIndTyK, VExpr.instL, VLevel.inst] using h0
    have hEv : HasTypeB InBound bud env U v [] (.const vNameEvalNativeBinRc []) vEvalBinTy :=
      .constDF hcEv rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokEv
    have hCtor : HasTypeB InBound bud env U v [] (.const vNameNativeBinWpCtor [])
        (wpCtorTyK symNat b0Nat b1Nat workCap) := by
      simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
        (IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := []) (ls1 := []) (ls2 := []) hWpE.hcCtor rfl rfl
          (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokWpCtor)
    have h1 := IsDefEqB.appDF hEv (hasTypeB_vSymExpr bud hB [] symNat)
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (hasTypeB_vBAExpr bud hB [] b0Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 (hasTypeB_vBAExpr bud hB [] b1Nat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3
      (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env U v hWpE [] workCap))
    simp only [VExpr.inst, Nat.lt_irrefl,
      vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
      ↓reduceIte] at h4
    have hLhs := IsDefEqB.appDF h4
      (by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hCtor)
    simp only [VExpr.inst] at hLhs
    have hRhs := hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env U v hWpE [] ret)
    have he1 := IsDefEqB.appDF hEq1 (hU64 [])
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add,
      VExpr.liftN, ↓reduceIte] at he1
    have he2 := IsDefEqB.appDF he1 hLhs; simp only [VExpr.inst] at he2
    have he3 := IsDefEqB.appDF he2 hRhs
    exact ⟨.zero, H.inBound_zero, by
      simpa [vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
        vSymExpr_instL, vBAExpr_instL, trNatLit_instL, VExpr.inst] using he3⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    let Γ3 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray []]
    have hb2 : HasTypeB InBound bud env U v Γ3 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound bud env U v Γ3 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.const vNameByteArray []]) (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound bud env U v Γ3 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray []])
            (A := .const vNameUInt64W [])))
    have hK0 := inBound_imax H (hB0 H v) (hB1 H v)
    have hK1 := inBound_imax H (hB1 H v) hK0
    have hK2 := inBound_imax H (hB1 H v) hK1
    exact ⟨_, inBound_imax H (hB1 H v) hK2, by
      simpa [vBvSolveTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        vSymExpr_instL] using
        IsDefEqB.forallEDF (hB1 H v) hK2 (hBA [])
          (.forallEDF (hB1 H v) hK1 (hBA _)
            (.forallEDF (hB1 H v) hK0 (hU64 _)
              (.forallEDF (hB0 H v) (hB1 H v)
                (hasTypeB_wpApp bud hB (hasTypeB_vSymExpr bud hB Γ3 symNat) hb2 hb1 hb0)
                (hU64 _))))⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameString []]
    have hb3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) (.const vNameString []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
    have hb2 : HasTypeB InBound bud env U v Γ4 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := [.const vNameString []]) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound bud env U v Γ4 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
            (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound bud env U v Γ4 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []])
            (A := .const vNameUInt64W [])))
    have hK0 := inBound_imax H (hB0 H v) (hB1 H v)
    have hK1 := inBound_imax H (hB1 H v) hK0
    have hK2 := inBound_imax H (hB1 H v) hK1
    have hK3 := inBound_imax H (hB1 H v) hK2
    exact ⟨_, inBound_imax H (hB1 H v) hK3, by
      simpa [vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL] using
        IsDefEqB.forallEDF (hB1 H v) hK3 (hStr [])
          (.forallEDF (hB1 H v) hK2 (hBA _)
            (.forallEDF (hB1 H v) hK1 (hBA _)
              (.forallEDF (hB1 H v) hK0 (hU64 _)
                (.forallEDF (hB0 H v) (hB1 H v)
                  (hasTypeB_wpApp bud hB hb3 hb2 hb1 hb0) (hU64 _)))))⟩
  · subst hci
    cases ls1 with | nil => cases hl1 | cons l1 r1 => cases r1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 r2 => cases r2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hle _ =>
    exact kissat10_const_ty_equiv_wpRec H bud hB (hw1 l1 (by simp)) (hw2 l2 (by simp)) hle
      (hB.hWpRecC _ (by simpa using hok)).1
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.zero, H.inBound_zero, by
      simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
        hasTypeB_wpApp bud hB (hasTypeB_vSymExpr bud hB [] symNat)
          (hasTypeB_vBAExpr bud hB [] b0Nat)
          (hasTypeB_vBAExpr bud hB [] b1Nat)
          (hasTypeB_natToU64 H bud hB (hasTypeB_trNatLit bud env U v hWpE [] workCap))⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hK0 := inBound_imax H (hB1 H v) (hB1 H v)
    have hK1 := inBound_imax H (hB1 H v) hK0
    have hK2 := inBound_imax H (hB1 H v) hK1
    exact ⟨_, inBound_imax H (hB1 H v) hK2, by
      simpa [wpIndTyK, VExpr.instL, VLevel.inst] using
        IsDefEqB.forallEDF (hB1 H v) hK2 (hStr [])
          (.forallEDF (hB1 H v) hK1 (hBA _)
            (.forallEDF (hB1 H v) hK0 (hBA _)
              (.forallEDF (hB1 H v) (hB1 H v) (hU64 _)
                (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (VLevel.equiv_refl _)
                  H.inBound_one))))⟩
  · subst hci
    cases ls1 with | nil => cases hl1 | cons u1 r1 =>
    cases r1 with | nil => cases hl1 | cons l1 r1' =>
    cases r1' with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons u2 r2 =>
    cases r2 with | nil => cases hl2 | cons l2 r2' =>
    cases r2' with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hue h1 => cases h1 with | cons hle _ =>
    obtain ⟨hBuS, hBlS, hokEq, hokRefl, _⟩ := hB.hEqRecC _ _ (by simpa using hok)
    exact kissat10_const_ty_equiv_eqRec H bud hB (hw1 u1 (by simp)) (hw2 u2 (by simp))
      (hw1 l1 (by simp)) (hw2 l2 (by simp)) hue hle hBuS hBlS hokEq hokRefl
  · subst hci
    cases ls1 with | nil => cases hl1 | cons l1 r1 => cases r1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 r2 => cases r2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hle _ =>
    obtain ⟨hBlS, hokEq⟩ := hB.hEqReflC _ (by simpa using hok)
    have hwl1 : l1.WF U := hw1 l1 (by simp); have hwl2 : l2.WF U := hw2 l2 (by simp)
    have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
    have hEqDF : IsDefEqB InBound bud env U v [.bvar 0, .sort l1]
        (.const vNameEq [l1]) (.const vNameEq [l2])
        (.forallE (.sort l1) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
      have h0 : IsDefEqB InBound bud env U v [.bvar 0, .sort l1]
          (.const vNameEq [l1]) (.const vNameEq [l2]) (eqIndTyK.instL [l1]) :=
        .constDF hEqE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hwl1)
          (fun _ h => by simp at h; exact h ▸ hwl2) (.cons hle .nil) (by simpa using hokEq)
      simpa [eqIndTyK, VExpr.instL, VLevel.inst] using h0
    have hA0 : HasTypeB InBound bud env U v [.sort l1] (.bvar 0) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := []) (A := .sort l1)))
    have hA1 : HasTypeB InBound bud env U v [.bvar 0, .sort l1] (.bvar 1) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := .sort l1))))
    have ha0 : HasTypeB InBound bud env U v [.bvar 0, .sort l1] (.bvar 0) (.bvar 1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.sort l1]) (A := .bvar 0)))
    have h1 := IsDefEqB.appDF hEqDF hA1
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add,
      VExpr.liftN_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha0
    simp only [VExpr.inst, VExpr.inst_liftN] at h2
    have h3 := IsDefEqB.appDF h2 ha0; simp only [VExpr.inst] at h3
    have hBlS' : InBound ((VLevel.succ l1).eval v) := hBlS
    have hI0 := inBound_imax H hBl (hB0 H v)
    refine ⟨_, inBound_imax H hBlS' hI0, ?_⟩
    simpa [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst] using
      IsDefEqB.forallEDF hBlS' hI0 (.sortDF hwl1 hwl2 hle hBlS')
        (.forallEDF hBl (hB0 H v) hA0 h3)
  · subst hci
    cases ls1 with | nil => cases hl1 | cons l1 r1 => cases r1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 r2 => cases r2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hle _ =>
    have hBlS := hB.hEqC _ (by simpa using hok)
    have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
    have hA0 : HasTypeB InBound bud env U v [.sort l1] (.bvar 0) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := []) (A := .sort l1)))
    have hA1 : HasTypeB InBound bud env U v [.bvar 0, .sort l1] (.bvar 1) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := .sort l1))))
    have hBlS' : InBound ((VLevel.succ l1).eval v) := hBlS
    have hI0 := inBound_imax H hBl (hB1 H v)
    have hI1 := inBound_imax H hBl hI0
    refine ⟨_, inBound_imax H hBlS' hI1, ?_⟩
    simpa [eqIndTyK, VExpr.instL, VLevel.inst] using
      IsDefEqB.forallEDF hBlS' hI1 (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) hle hBlS')
        (.forallEDF hBl hI0 hA0 (.forallEDF hBl (hB1 H v) hA1
          (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial
            (VLevel.equiv_refl _) H.inBound_one)))
  · subst hci
    cases ls1 with | nil => cases hl1 | cons l1 r1 => cases r1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 r2 => cases r2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hle _ =>
    exact kissat10_const_ty_equiv_struct1 H bud hWpE.hBA (hw1 l1 (by simp)) (hw2 l2 (by simp)) hle
      (hB.hBARec _ (by simpa using hok)).1
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨_, inBound_imax H (hB1 H v) (hB1 H v), by
      simpa [VExpr.instL] using IsDefEqB.forallEDF (hB1 H v) (hB1 H v) (hN []) (hBA _)⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ (.succ .zero), hB.hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB.hB2⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ (.succ .zero), hB.hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB.hB2⟩
  · subst hci
    cases ls1 with | nil => cases hl1 | cons l1 r1 => cases r1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 r2 => cases r2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hle _ =>
    exact kissat10_const_ty_equiv_struct1 H bud hWpE.hStr (hw1 l1 (by simp)) (hw2 l2 (by simp)) hle
      (hB.hStrRec _ (by simpa using hok)).1
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨_, inBound_imax H (hB1 H v) (hB1 H v), by
      simpa [VExpr.instL] using IsDefEqB.forallEDF (hB1 H v) (hB1 H v) (hN []) (hStr _)⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ (.succ .zero), hB.hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB.hB2⟩
  · subst hci
    cases ls1 with | nil => cases hl1 | cons l1 r1 => cases r1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 r2 => cases r2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hle _ =>
    have hBlS := (hB.hNRec _ (by simpa using hok)).1
    have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
    let mot1 : VExpr := .forallE (.const vNameNat []) (.sort l1)
    let mot2 : VExpr := .forallE (.const vNameNat []) (.sort l2)
    let mz1 : VExpr := .app (.bvar 0) (.const vNameNatZero [])
    let ms1 : VExpr := .forallE (.const vNameNat [])
      (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
    have hMot : IsDefEqB InBound bud env U v [] mot1 mot2
        (.sort (.imax (.succ .zero) (.succ l1))) :=
      .forallEDF H.inBound_one hBlS (hN _) (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) hle hBlS)
    have hMotU : InBound ((VLevel.imax (.succ .zero) (.succ l1)).eval v) :=
      ibImax H H.inBound_one hBlS
    have hMz : HasTypeB InBound bud env U v [mot1] mz1 (.sort l1) := by
      have hm0 : HasTypeB InBound bud env U v [mot1] (.bvar 0) mot1 := by
        simpa [HasTypeB, mot1, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.zero (Γ := []) (A := mot1)))
      simpa [HasTypeB, mz1, VExpr.inst] using IsDefEqB.appDF hm0 (hZ _)
    have hMs : HasTypeB InBound bud env U v [mz1, mot1] ms1
        (.sort (.imax (.succ .zero) (.imax l1 l1))) := by
      have hm2 : HasTypeB InBound bud env U v [.const vNameNat [], mz1, mot1] (.bvar 2) mot1 := by
        simpa [HasTypeB, mot1, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.succ (.succ (.zero (Γ := []) (A := mot1)))))
      have hn0 : HasTypeB InBound bud env U v [.const vNameNat [], mz1, mot1] (.bvar 0)
          (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.zero (Γ := [mz1, mot1]) (A := .const vNameNat [])))
      have hP0 : HasTypeB InBound bud env U v [.const vNameNat [], mz1, mot1]
          (.app (.bvar 2) (.bvar 0)) (.sort l1) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm2 hn0
      have hm3 : HasTypeB InBound bud env U v
          [.app (.bvar 2) (.bvar 0), .const vNameNat [], mz1, mot1] (.bvar 3) mot1 := by
        simpa [HasTypeB, mot1, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.succ (.succ (.succ (.zero (Γ := []) (A := mot1))))))
      have hn1 : HasTypeB InBound bud env U v
          [.app (.bvar 2) (.bvar 0), .const vNameNat [], mz1, mot1] (.bvar 1)
          (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.succ (.zero (Γ := [mz1, mot1]) (A := .const vNameNat []))))
      have hSn1 : HasTypeB InBound bud env U v
          [.app (.bvar 2) (.bvar 0), .const vNameNat [], mz1, mot1]
          (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hS _) hn1
      exact .forallEDF H.inBound_one (ibImax H hBl hBl) (hN _)
        (.forallEDF hBl hBl hP0 (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm3 hSn1))
    have hMsU : InBound ((VLevel.imax (.succ .zero) (.imax l1 l1)).eval v) :=
      ibImax H H.inBound_one (ibImax H hBl hBl)
    have hTail : HasTypeB InBound bud env U v [ms1, mz1, mot1]
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))
        (.sort (.imax (.succ .zero) l1)) := by
      have hm3 : HasTypeB InBound bud env U v [.const vNameNat [], ms1, mz1, mot1]
          (.bvar 3) mot1 := by
        simpa [HasTypeB, mot1, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.succ (.succ (.succ (.zero (Γ := []) (A := mot1))))))
      have hn0 : HasTypeB InBound bud env U v [.const vNameNat [], ms1, mz1, mot1] (.bvar 0)
          (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.zero (Γ := [ms1, mz1, mot1]) (A := .const vNameNat [])))
      exact .forallEDF H.inBound_one hBl (hN _)
        (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm3 hn0)
    have hT0 := inBound_imax H (hB1 H v) hBl
    have hT1 := inBound_imax H hMsU hT0
    have hT2 := inBound_imax H hBl hT1
    refine ⟨_, inBound_imax H hMotU hT2, ?_⟩
    simpa [natRecTyK, VExpr.instL, VLevel.inst] using
      IsDefEqB.forallEDF hMotU hT2 hMot
        (.forallEDF hBl hT1 hMz (.forallEDF hMsU hT0 hMs hTail))
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨_, inBound_imax H (hB1 H v) (hB1 H v), by
      simpa [VExpr.instL] using IsDefEqB.forallEDF (hB1 H v) (hB1 H v) (hN []) (hN _)⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ .zero, H.inBound_one, by simpa [HasTypeB, VExpr.instL] using hN []⟩
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ (.succ .zero), hB.hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB.hB2⟩
  · subst hci
    cases ls1 with | nil => cases hl1 | cons l1 r1 => cases r1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 r2 => cases r2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hle _ =>
    have hBlS := hB.hFRec _ (by simpa using hok)
    have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
    let mot1 : VExpr := .forallE (.const vNameFalse []) (.sort l1)
    let mot2 : VExpr := .forallE (.const vNameFalse []) (.sort l2)
    have hMot : IsDefEqB InBound bud env U v [] mot1 mot2
        (.sort (.imax .zero (.succ l1))) :=
      .forallEDF H.inBound_zero hBlS (hF _) (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) hle hBlS)
    have hMotU : InBound ((VLevel.imax .zero (.succ l1)).eval v) := ibImax H H.inBound_zero hBlS
    have hTail : HasTypeB InBound bud env U v [mot1]
        (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0)))
        (.sort (.imax .zero l1)) := by
      have hm1 : HasTypeB InBound bud env U v [.const vNameFalse [], mot1] (.bvar 1) mot1 := by
        simpa [HasTypeB, mot1, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.succ (.zero (Γ := []) (A := mot1))))
      have hf0 : HasTypeB InBound bud env U v [.const vNameFalse [], mot1] (.bvar 0)
          (.const vNameFalse []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (.zero (Γ := [mot1]) (A := .const vNameFalse [])))
      exact .forallEDF H.inBound_zero hBl (hF _)
        (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1 hf0)
    have hT0 := inBound_imax H (hB0 H v) hBl
    refine ⟨_, inBound_imax H hMotU hT0, ?_⟩
    simpa [falseRecTyK, VExpr.instL, VLevel.inst] using IsDefEqB.forallEDF hMotU hT0 hMot hTail
  · subst hci
    cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ .zero, H.inBound_one, .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one⟩

/-! ## 4. Main Theorems (`defEqsSynInvB_kissat10Param` & `defEqsLamInvCastB_kissat10Param`) -/

include H in
/-- Full syntactic inversion + constant-type congruence (`DefEqsSynInvB`) for `envKissat10Param`. -/
theorem defEqsSynInvB_kissat10Param {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret) :
    DefEqsSynInvB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) := by
  let env := envKissat10Param symNat b0Nat b1Nat workCap ret ret
  obtain ⟨_, _, _, _, _, _, hWpE, hcEv, _, hcBv, _, _⟩ :=
    envKissat10Param_lookups symNat b0Nat b1Nat workCap ret hB
  have hNoPi : ∀ df, env.defeqs df →
      (∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B) := fun df hdf => by
    rcases kissat10_defeqs_cases hdf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun _ _ h => by
        simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK,
          vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK, vEvalBinDf, vBvSolveDf] at h,
      fun _ _ h => by
        simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK,
          vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK, vEvalBinDf, vEvalBinVal,
          vBvSolveDf, vBvSolveVal] at h⟩
  refine
    { pi_inv := fun df _ hdf _ _ =>
        ⟨fun A B h => absurd h ((hNoPi df hdf).1 A B),
         fun A B h => absurd h ((hNoPi df hdf).2 A B)⟩
      no_sort := fun df hdf => by
        rcases kissat10_defeqs_cases hdf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vBvSolveDf] at h,
          fun _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vEvalBinVal, vBvSolveDf, vBvSolveVal] at h⟩
      no_forallE := hNoPi
      no_app := fun df hdf => by
        rcases kissat10_defeqs_cases hdf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vBvSolveDf] at h,
          fun _ _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vEvalBinVal, vBvSolveDf, vBvSolveVal] at h⟩
      const_ty := fun df _ hdf _ _ => by
        rcases kissat10_defeqs_cases hdf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          try exact ⟨fun _ _ h => by
              simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
                struct1ProjRedDfK, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK] at h,
            fun _ _ h => by
              simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
                struct1ProjRedDfK, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK] at h⟩
        · refine ⟨fun c ls h => ?_, fun c ls h => ?_⟩
          · simp [vUInt64DfW] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨_, hWpE.hcU, rfl, (fun _ h => nomatch h), rfl⟩
          · simp [vUInt64DfW] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨_, hWpE.hStr.hcN, rfl, (fun _ h => nomatch h), rfl⟩
        · refine ⟨fun c ls h => ?_, fun _ _ h => by simp [vEvalBinDf, vEvalBinVal] at h⟩
          simp [vEvalBinDf] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨_, hcEv, rfl, (fun _ h => nomatch h), by
            simp [vEvalBinDf, vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
              VExpr.instL]⟩
        · refine ⟨fun c ls h => ?_, fun _ _ h => by simp [vBvSolveDf, vBvSolveVal] at h⟩
          simp [vBvSolveDf] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨_, hcBv, rfl, (fun _ h => nomatch h), by
            simp [vBvSolveDf, vBvSolveTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
              VExpr.instL, vSymExpr_instL]⟩
      lam_ty := fun df us hdf hlen hok => by
        rcases kissat10_defeqs_cases hdf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · cases us with | nil => cases hlen | cons k r =>
          cases r with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBkS, hokR, _⟩ := hB.hNIotaZ k hok
          exact (kissat10_lam_nat H bud hB hBkS hokR).1
        · cases us with | nil => cases hlen | cons k r =>
          cases r with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBkS, hokR, _⟩ := hB.hNIotaS k hok
          exact (kissat10_lam_nat H bud hB hBkS hokR).2
        · cases us with | nil => cases hlen | cons k r =>
          cases r with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBkS, hokR⟩ := hB.hStrIota k hok
          exact (kissat10_lam_struct1 H bud hWpE.hStr).1 k hBkS hokR
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kissat10_lam_struct1 H bud hWpE.hStr).2.1
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kissat10_lam_struct1 H bud hWpE.hStr).2.2
        · exact ⟨fun _ _ h => by simp [vUInt64DfW] at h, fun _ _ h => by simp [vUInt64DfW] at h⟩
        · cases us with | nil => cases hlen | cons k r =>
          cases r with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBkS, hokR⟩ := hB.hBAIota k hok
          exact (kissat10_lam_struct1 H bud hWpE.hBA).1 k hBkS hokR
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kissat10_lam_struct1 H bud hWpE.hBA).2.1
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kissat10_lam_struct1 H bud hWpE.hBA).2.2
        · cases us with | nil => cases hlen | cons u0 r =>
          cases r with | nil => cases hlen | cons k0 r' =>
          cases r' with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBuS, hBkS, hokEq, hokRefl, hokRec⟩ := hB.hEqIota u0 k0 hok
          exact (kissat10_lam_eq H bud hB hBuS hBkS hokEq hokRefl hokRec).1
        · cases us with | nil => cases hlen | cons u0 r =>
          cases r with | nil => cases hlen | cons k0 r' =>
          cases r' with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBuS, hBkS, hokEq, hokRefl, hokRec⟩ := hB.hEqK u0 k0 hok
          exact (kissat10_lam_eq H bud hB hBuS hBkS hokEq hokRefl hokRec).2
        · cases us with | nil => cases hlen | cons k r =>
          cases r with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBkS, hokRec⟩ := hB.hWpIota k hok
          exact (kissat10_lam_wp H bud hB hBkS hokRec).1
        · cases us with | nil => cases hlen | cons k r =>
          cases r with | cons _ _ => cases hlen | nil =>
          obtain ⟨hBkS, hokRec⟩ := hB.hWpK k hok
          exact (kissat10_lam_wp H bud hB hBkS hokRec).2
        · cases us with | cons _ _ => cases hlen | nil =>
          exact ⟨fun _ _ h => by simp [vEvalBinDf] at h, (kissat10_lam_defns H bud hB).1⟩
        · cases us with | cons _ _ => cases hlen | nil =>
          exact ⟨fun _ _ h => by simp [vBvSolveDf] at h, (kissat10_lam_defns H bud hB).2⟩
      const_ty_equiv := fun hc hl1 hl2 hw1 hw2 heq hok =>
        kissat10_const_ty_equiv H bud hB hc hl1 hl2 hw1 hw2 heq hok }

include H in
/-- Cast-lifted `lam`-inversion (`DefEqsLamInvCastB`) for `envKissat10Param` at arbitrary `oc`. -/
theorem defEqsLamInvCastB_kissat10Param {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {symNat b0Nat b1Nat workCap ret : Nat}
    (hB : Kissat10BudOk InBound bud symNat b0Nat b1Nat workCap ret) :
    DefEqsLamInvCastB InBound bud (envKissat10Param symNat b0Nat b1Nat workCap ret ret) oc := by
  have hSyn := defEqsSynInvB_kissat10Param H bud hB
  intro df us hd hlen hok
  obtain ⟨hL, hR⟩ := hSyn.lam_ty df us hd hlen hok
  exact ⟨fun A b h => let ⟨u, B, _, hBu, _, hA, hb⟩ := hL A b h
           ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
         fun A b h => let ⟨u, B, _, hBu, _, hA, hb⟩ := hR A b h
           ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩

end SynInvSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 defEqsSynInvB_kissat10Param
#assert_std3 defEqsLamInvCastB_kissat10Param

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv
