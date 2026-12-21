/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl Mode-V `bs_kissat` Prefix `GEnvModel` & Head Disjointness
(`SingleFile/UnivKissat10ModeVStepsGEnv`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) unified Kripke-glued
semantic model and head-disjointness library across ALL 11 prefixes `k = 0..10` of `bs_kissat`
(`ret = 0`, `envKissat0..envKissat9ModeV`) and `bs_kissat_cic` / Mode-V faithful (`ret = 20`,
`envKissat0..envKissat10`):

1. Exact `Closed`, constant-case, defeq-case, and prefix-lookup bundles (`k = 0..10`, any `ret`).
2. Unified `gKissatPrefixM` and **`gEnvModel_kissatPrefix`** (`GEnvModel boundedHierarchy8` across
   all `k = 0..10`, any `ret`, any `U`, any `hvPos : ∀ i < U, 1 ≤ v i`).
3. Monotone lifting `isDefEqCastB_kissatPrefix_to_10` / `ctxWfCastB_kissatPrefix_to_10` and direct
   prefix head-disjointness theorems (`pi_ind_disj_kissatPrefix`, `sort_ind_disj_kissatPrefix`,
   `quot_inj_kissatPrefix`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNatRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEqRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelDefns
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvHead
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsGEnv leaked arch imports: {arch.toList}"

private theorem mk1_ne_mk1 {a b : String} (h : a ≠ b) : VName.mkStr1 a ≠ VName.mkStr1 b :=
  fun heq => by injection heq with _ h'; exact h (String.toUTF8_toList_inj h')

private theorem mk2_ne_mk2_fst {a1 a2 b1 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 :=
  fun heq => by injection heq with h1 _; exact mk1_ne_mk1 h h1

local macro "kp_ite" : tactic => `(tactic| (
  repeat first
    | rfl
    | rw [ite_eq_left rfl]
    | (split
       · rename_i hEqName
         exfalso
         revert hEqName
         first
           | exact mk1_ne_mk1 (by decide)
           | exact VName.mkStr1_ne_mkStr2 _ _ _
           | exact (VName.mkStr1_ne_mkStr2 _ _ _).symm
           | exact mk2_ne_mk2_fst (by decide)
           | exact VName.mkStr2_ne_of_snd_ne (by decide))))

public section

/-! ## 1. Exact Prefix Closure, Constant/DefEq Cases, & Lookup Bundles (`k = 0..10`) -/

/-- Every prefix environment `kissatPrefixEnv ret k` (`k = 0..10`) is closed (`WF`). -/
theorem kissatPrefixEnv_closed (ret k : Nat) : (kissatPrefixEnv ret k).Closed :=
  (wfStd3CastB7_kissatPrefix ret k).closed

/-- Budget transfer from `budKissat10Param ... ret` down to `kissatPrefixBud ret k` on any
constant declared in `kissatPrefixEnv ret k`. -/
theorem kissatPrefix_okC {ret k : Nat} (hk : k ≤ 10) {c : VName} {ci : VConstant} {us : List Nat}
    (hc : (kissatPrefixEnv ret k).constants c = some ci)
    (hok : (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
      ret).okConst c us) :
    (kissatPrefixBud ret k).okConst c us :=
  (kissatPrefixBud_okConst_iff_10 ret k hk (by simp [hc])).mpr hok

/-- Budget transfer from `kissatPrefixBud ret k` up to `budKissat10Param ... ret` on any
constant declared in `kissatPrefixEnv ret k`. -/
theorem kissatPrefix_okC_to10 {ret k : Nat} (hk : k ≤ 10) {c : VName} {ci : VConstant}
    {us : List Nat} (hc : (kissatPrefixEnv ret k).constants c = some ci)
    (hok : (kissatPrefixBud ret k).okConst c us) :
    (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).okConst
      c us :=
  (kissatPrefixBud_okConst_iff_10 ret k hk (by simp [hc])).mp hok

/-- Budget transfer from `budKissat10Param ... ret` down to `kissatPrefixBud ret k` on any
defeq rule present in `kissatPrefixEnv ret k`. -/
theorem kissatPrefix_okD {ret k : Nat} (hk : k ≤ 10) {df : VDefEq} {us : List Nat}
    (hd : (kissatPrefixEnv ret k).defeqs df)
    (hok : (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
      ret).okDefEq df us) :
    (kissatPrefixBud ret k).okDefEq df us :=
  (kissatPrefixBud_okDefEq_iff_10 ret k hk hd).mpr hok

/-- Budget transfer from `kissatPrefixBud ret k` up to `budKissat10Param ... ret` on any
defeq rule present in `kissatPrefixEnv ret k`. -/
theorem kissatPrefix_okD_to10 {ret k : Nat} (hk : k ≤ 10) {df : VDefEq} {us : List Nat}
    (hd : (kissatPrefixEnv ret k).defeqs df)
    (hok : (kissatPrefixBud ret k).okDefEq df us) :
    (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).okDefEq
      df us :=
  (kissatPrefixBud_okDefEq_iff_10 ret k hk hd).mp hok

/-- Exhaustive constant classification across `kissatPrefixEnv ret k` (`k ≤ 10`) with exact
lower bound on `k` for each of the 22 constants. -/
theorem kissatPrefixEnv_const_cases {ret k : Nat} (hk : k ≤ 10) {c : VName} {ci : VConstant}
    (hc : (kissatPrefixEnv ret k).constants c = some ci) :
    (10 ≤ k ∧ c = vNameKissatUnsatOk ∧
      ci = ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret⟩) ∨
    (9 ≤ k ∧ c = vNameBvSolveRc ∧ ci = ⟨0, vBvSolveTy kissatSymNat⟩) ∨
    (8 ≤ k ∧ c = vNameEvalNativeBinRc ∧ ci = ⟨0, vEvalBinTy⟩) ∨
    (7 ≤ k ∧ c = vNameNativeBinWp.mkRec ∧
      ci = ⟨1, wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩) ∨
    (7 ≤ k ∧ c = vNameNativeBinWpCtor ∧
      ci = ⟨0, wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩) ∨
    (7 ≤ k ∧ c = vNameNativeBinWp ∧ ci = ⟨0, wpIndTyK⟩) ∨
    (6 ≤ k ∧ c = vNameEq.mkRec ∧ ci = ⟨2, eqRecTyK⟩) ∨
    (6 ≤ k ∧ c = vNameEqRefl ∧ ci = ⟨1, eqReflTyK⟩) ∨
    (6 ≤ k ∧ c = vNameEq ∧ ci = ⟨1, eqIndTyK⟩) ∨
    (5 ≤ k ∧ c = vNameByteArray.mkRec ∧
      ci = ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩) ∨
    (5 ≤ k ∧ c = vNameByteArrayMk ∧
      ci = ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩) ∨
    (5 ≤ k ∧ c = vNameByteArray ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
    (4 ≤ k ∧ c = vNameUInt64W ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
    (3 ≤ k ∧ c = vNameString.mkRec ∧ ci = ⟨1, struct1RecTyK vNameString vNameStringMk⟩) ∨
    (3 ≤ k ∧ c = vNameStringMk ∧
      ci = ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩) ∨
    (3 ≤ k ∧ c = vNameString ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
    (2 ≤ k ∧ c = vNameNat.mkRec ∧ ci = ⟨1, natRecTyK⟩) ∨
    (2 ≤ k ∧ c = vNameNatSucc ∧ ci = ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩) ∨
    (2 ≤ k ∧ c = vNameNatZero ∧ ci = ⟨0, .const vNameNat []⟩) ∨
    (2 ≤ k ∧ c = vNameNat ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
    (1 ≤ k ∧ c = vNameFalse.mkRec ∧ ci = ⟨1, falseRecTyK⟩) ∨
    (1 ≤ k ∧ c = vNameFalse ∧ ci = ⟨0, .sort .zero⟩) := by
  induction k with
  | zero => simp [kissatPrefixEnv, Spec.VEnv.empty] at hc
  | succ m ih =>
    have hLift :
        ((10 ≤ m ∧ c = vNameKissatUnsatOk ∧
          ci = ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret⟩) ∨
        (9 ≤ m ∧ c = vNameBvSolveRc ∧ ci = ⟨0, vBvSolveTy kissatSymNat⟩) ∨
        (8 ≤ m ∧ c = vNameEvalNativeBinRc ∧ ci = ⟨0, vEvalBinTy⟩) ∨
        (7 ≤ m ∧ c = vNameNativeBinWp.mkRec ∧
          ci = ⟨1, wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩) ∨
        (7 ≤ m ∧ c = vNameNativeBinWpCtor ∧
          ci = ⟨0, wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩) ∨
        (7 ≤ m ∧ c = vNameNativeBinWp ∧ ci = ⟨0, wpIndTyK⟩) ∨
        (6 ≤ m ∧ c = vNameEq.mkRec ∧ ci = ⟨2, eqRecTyK⟩) ∨
        (6 ≤ m ∧ c = vNameEqRefl ∧ ci = ⟨1, eqReflTyK⟩) ∨
        (6 ≤ m ∧ c = vNameEq ∧ ci = ⟨1, eqIndTyK⟩) ∨
        (5 ≤ m ∧ c = vNameByteArray.mkRec ∧
          ci = ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩) ∨
        (5 ≤ m ∧ c = vNameByteArrayMk ∧
          ci = ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩) ∨
        (5 ≤ m ∧ c = vNameByteArray ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (4 ≤ m ∧ c = vNameUInt64W ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (3 ≤ m ∧ c = vNameString.mkRec ∧ ci = ⟨1, struct1RecTyK vNameString vNameStringMk⟩) ∨
        (3 ≤ m ∧ c = vNameStringMk ∧
          ci = ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩) ∨
        (3 ≤ m ∧ c = vNameString ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (2 ≤ m ∧ c = vNameNat.mkRec ∧ ci = ⟨1, natRecTyK⟩) ∨
        (2 ≤ m ∧ c = vNameNatSucc ∧
          ci = ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩) ∨
        (2 ≤ m ∧ c = vNameNatZero ∧ ci = ⟨0, .const vNameNat []⟩) ∨
        (2 ≤ m ∧ c = vNameNat ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (1 ≤ m ∧ c = vNameFalse.mkRec ∧ ci = ⟨1, falseRecTyK⟩) ∨
        (1 ≤ m ∧ c = vNameFalse ∧ ci = ⟨0, .sort .zero⟩)) →
        (10 ≤ m + 1 ∧ c = vNameKissatUnsatOk ∧
          ci = ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret⟩) ∨
        (9 ≤ m + 1 ∧ c = vNameBvSolveRc ∧ ci = ⟨0, vBvSolveTy kissatSymNat⟩) ∨
        (8 ≤ m + 1 ∧ c = vNameEvalNativeBinRc ∧ ci = ⟨0, vEvalBinTy⟩) ∨
        (7 ≤ m + 1 ∧ c = vNameNativeBinWp.mkRec ∧
          ci = ⟨1, wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩) ∨
        (7 ≤ m + 1 ∧ c = vNameNativeBinWpCtor ∧
          ci = ⟨0, wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩) ∨
        (7 ≤ m + 1 ∧ c = vNameNativeBinWp ∧ ci = ⟨0, wpIndTyK⟩) ∨
        (6 ≤ m + 1 ∧ c = vNameEq.mkRec ∧ ci = ⟨2, eqRecTyK⟩) ∨
        (6 ≤ m + 1 ∧ c = vNameEqRefl ∧ ci = ⟨1, eqReflTyK⟩) ∨
        (6 ≤ m + 1 ∧ c = vNameEq ∧ ci = ⟨1, eqIndTyK⟩) ∨
        (5 ≤ m + 1 ∧ c = vNameByteArray.mkRec ∧
          ci = ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩) ∨
        (5 ≤ m + 1 ∧ c = vNameByteArrayMk ∧
          ci = ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩) ∨
        (5 ≤ m + 1 ∧ c = vNameByteArray ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (4 ≤ m + 1 ∧ c = vNameUInt64W ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (3 ≤ m + 1 ∧ c = vNameString.mkRec ∧
          ci = ⟨1, struct1RecTyK vNameString vNameStringMk⟩) ∨
        (3 ≤ m + 1 ∧ c = vNameStringMk ∧
          ci = ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩) ∨
        (3 ≤ m + 1 ∧ c = vNameString ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (2 ≤ m + 1 ∧ c = vNameNat.mkRec ∧ ci = ⟨1, natRecTyK⟩) ∨
        (2 ≤ m + 1 ∧ c = vNameNatSucc ∧
          ci = ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩) ∨
        (2 ≤ m + 1 ∧ c = vNameNatZero ∧ ci = ⟨0, .const vNameNat []⟩) ∨
        (2 ≤ m + 1 ∧ c = vNameNat ∧ ci = ⟨0, .sort (.succ .zero)⟩) ∨
        (1 ≤ m + 1 ∧ c = vNameFalse.mkRec ∧ ci = ⟨1, falseRecTyK⟩) ∨
        (1 ≤ m + 1 ∧ c = vNameFalse ∧ ci = ⟨0, .sort .zero⟩) := fun h => by
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h
      · exact Or.inl ⟨by omega, h.2⟩
      · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨by omega, h.2⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨by omega, h.2⟩))))))))))))))))))))
    match m with
    | 0 =>
      change envKissat1.constants c = some ci at hc; rw [envKissat1_const_eq] at hc
      split at hc
      · injection hc with h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Nat.le_refl 1, ‹_›, h.symm⟩))))))))))))))))))))
      · split at hc
        · injection hc with h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨Nat.le_refl 1, ‹_›, h.symm⟩))))))))))))))))))))
        · cases hc
    | 1 =>
      change envKissat2.constants c = some ci at hc; rw [envKissat2_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Nat.le_refl 2, ‹_›, h.symm⟩))))))))))))))))
      · split at hc
        · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨Nat.le_refl 2, ‹_›, h.symm⟩)))))))))))))))))
        · split at hc
          · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨Nat.le_refl 2, ‹_›, h.symm⟩))))))))))))))))))
          · split at hc
            · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 2, ‹_›, h.symm⟩)))))))))))))))))))
            · exact hLift (ih (by omega) hc)
    | 2 =>
      change envKissat3.constants c = some ci at hc; rw [envKissat3_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 3, ‹_›, h.symm⟩)))))))))))))
      · split at hc
        · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨Nat.le_refl 3, ‹_›, h.symm⟩))))))))))))))
        · split at hc
          · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨Nat.le_refl 3, ‹_›, h.symm⟩)))))))))))))))
          · exact hLift (ih (by omega) hc)
    | 3 =>
      change envKissat4.constants c = some ci at hc; rw [envKissat4_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 4, ‹_›, h.symm⟩))))))))))))
      · exact hLift (ih (by omega) hc)
    | 4 =>
      change envKissat5.constants c = some ci at hc; rw [envKissat5_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨Nat.le_refl 5, ‹_›, h.symm⟩)))))))))
      · split at hc
        · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 5, ‹_›, h.symm⟩))))))))))
        · split at hc
          · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 5, ‹_›, h.symm⟩)))))))))))
          · exact hLift (ih (by omega) hc)
    | 5 =>
      change envKissat6.constants c = some ci at hc; rw [envKissat6_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Nat.le_refl 6, ‹_›, h.symm⟩))))))
      · split at hc
        · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨Nat.le_refl 6, ‹_›, h.symm⟩)))))))
        · split at hc
          · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨Nat.le_refl 6, ‹_›, h.symm⟩))))))))
          · exact hLift (ih (by omega) hc)
    | 6 =>
      change envKissat7.constants c = some ci at hc; rw [envKissat7, envKissat7Param_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 7, ‹_›, h.symm⟩)))
      · split at hc
        · injection hc with h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 7, ‹_›, h.symm⟩))))
        · split at hc
          · injection hc with h
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 7, ‹_›, h.symm⟩)))))
          · exact hLift (ih (by omega) hc)
    | 7 =>
      change (envKissat8Param _ _ _ _ ret).constants c = some ci at hc
      rw [envKissat8Param_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 8, ‹_›, h.symm⟩))
      · exact hLift (ih (by omega) hc)
    | 8 =>
      change (envKissat9Param _ _ _ _ ret).constants c = some ci at hc
      rw [envKissat9Param_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inr (Or.inl ⟨Nat.le_refl 9, ‹_›, h.symm⟩)
      · exact hLift (ih (by omega) hc)
    | 9 =>
      change (envKissat10Param _ _ _ _ ret ret).constants c = some ci at hc
      rw [envKissat10Param_const_eq] at hc
      split at hc
      · injection hc with h; exact Or.inl ⟨Nat.le_refl 10, ‹_›, h.symm⟩
      · exact hLift (ih (by omega) hc)
    | _ + 10 => omega

/-- Exhaustive defeq classification across `kissatPrefixEnv ret k` (`k ≤ 10`) with exact lower
bound on `k` for each of the 15 defeq rules. -/
theorem kissatPrefixEnv_defeqs_cases {ret k : Nat} (hk : k ≤ 10) {df : VDefEq}
    (hd : (kissatPrefixEnv ret k).defeqs df) :
    (2 ≤ k ∧ df = natIotaZeroDfK) ∨
    (2 ≤ k ∧ df = natIotaSuccDfK) ∨
    (3 ≤ k ∧ df = struct1IotaDfK vNameString vNameStringMk) ∨
    (3 ≤ k ∧ df = struct1EtaDfK vNameString vNameStringMk) ∨
    (3 ≤ k ∧ df = struct1ProjRedDfK vNameString vNameStringMk) ∨
    (4 ≤ k ∧ df = vUInt64DfW) ∨
    (5 ≤ k ∧ df = struct1IotaDfK vNameByteArray vNameByteArrayMk) ∨
    (5 ≤ k ∧ df = struct1EtaDfK vNameByteArray vNameByteArrayMk) ∨
    (5 ≤ k ∧ df = struct1ProjRedDfK vNameByteArray vNameByteArrayMk) ∨
    (6 ≤ k ∧ df = eqIotaDfK) ∨
    (6 ≤ k ∧ df = eqKDfK) ∨
    (7 ≤ k ∧ df = wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) ∨
    (7 ≤ k ∧ df = wpKDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) ∨
    (8 ≤ k ∧ df = vEvalBinDf ret) ∨
    (9 ≤ k ∧ df = vBvSolveDf kissatSymNat) := by
  induction k with
  | zero => exact False.elim hd
  | succ m ih =>
    have hLift :
        ((2 ≤ m ∧ df = natIotaZeroDfK) ∨ (2 ≤ m ∧ df = natIotaSuccDfK) ∨
        (3 ≤ m ∧ df = struct1IotaDfK vNameString vNameStringMk) ∨
        (3 ≤ m ∧ df = struct1EtaDfK vNameString vNameStringMk) ∨
        (3 ≤ m ∧ df = struct1ProjRedDfK vNameString vNameStringMk) ∨
        (4 ≤ m ∧ df = vUInt64DfW) ∨
        (5 ≤ m ∧ df = struct1IotaDfK vNameByteArray vNameByteArrayMk) ∨
        (5 ≤ m ∧ df = struct1EtaDfK vNameByteArray vNameByteArrayMk) ∨
        (5 ≤ m ∧ df = struct1ProjRedDfK vNameByteArray vNameByteArrayMk) ∨
        (6 ≤ m ∧ df = eqIotaDfK) ∨ (6 ≤ m ∧ df = eqKDfK) ∨
        (7 ≤ m ∧ df = wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) ∨
        (7 ≤ m ∧ df = wpKDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) ∨
        (8 ≤ m ∧ df = vEvalBinDf ret) ∨ (9 ≤ m ∧ df = vBvSolveDf kissatSymNat)) →
        (2 ≤ m + 1 ∧ df = natIotaZeroDfK) ∨ (2 ≤ m + 1 ∧ df = natIotaSuccDfK) ∨
        (3 ≤ m + 1 ∧ df = struct1IotaDfK vNameString vNameStringMk) ∨
        (3 ≤ m + 1 ∧ df = struct1EtaDfK vNameString vNameStringMk) ∨
        (3 ≤ m + 1 ∧ df = struct1ProjRedDfK vNameString vNameStringMk) ∨
        (4 ≤ m + 1 ∧ df = vUInt64DfW) ∨
        (5 ≤ m + 1 ∧ df = struct1IotaDfK vNameByteArray vNameByteArrayMk) ∨
        (5 ≤ m + 1 ∧ df = struct1EtaDfK vNameByteArray vNameByteArrayMk) ∨
        (5 ≤ m + 1 ∧ df = struct1ProjRedDfK vNameByteArray vNameByteArrayMk) ∨
        (6 ≤ m + 1 ∧ df = eqIotaDfK) ∨ (6 ≤ m + 1 ∧ df = eqKDfK) ∨
        (7 ≤ m + 1 ∧ df = wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) ∨
        (7 ≤ m + 1 ∧ df = wpKDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) ∨
        (8 ≤ m + 1 ∧ df = vEvalBinDf ret) ∨ (9 ≤ m + 1 ∧ df = vBvSolveDf kissatSymNat) := by
      intro h; rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl ⟨by omega, h.2⟩
      · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega, h.2⟩))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨by omega, h.2⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h.2⟩)))))))))))))
    match m with
    | 0 => exact False.elim ((envKissat1_defeqs_iff df).mp hd)
    | 1 =>
      rcases (envKissat2_defeqs_iff df).mp hd with rfl | rfl
      · exact Or.inl ⟨Nat.le_refl 2, rfl⟩
      · exact Or.inr (Or.inl ⟨Nat.le_refl 2, rfl⟩)
    | 2 =>
      rcases (envKissat3_defeqs_iff df).mp hd with h0 | rfl | rfl | rfl
      · exact hLift (ih (by omega) h0)
      · exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 3, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 3, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 3, rfl⟩))))
    | 3 =>
      rcases (envKissat4_defeqs_iff df).mp hd with h0 | rfl
      · exact hLift (ih (by omega) h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 4, rfl⟩)))))
    | 4 =>
      rcases (envKissat5_defeqs_iff df).mp hd with h0 | rfl | rfl | rfl
      · exact hLift (ih (by omega) h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 5, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Nat.le_refl 5, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Nat.le_refl 5, rfl⟩))))))))
    | 5 =>
      rcases (envKissat6_defeqs_iff df).mp hd with h0 | rfl | rfl
      · exact hLift (ih (by omega) h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Nat.le_refl 6, rfl⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Nat.le_refl 6, rfl⟩))))))))))
    | 6 =>
      rcases (envKissat7Param_defeqs_iff _ _ _ _ df).mp hd with h0 | rfl | rfl
      · exact hLift (ih (by omega) h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨Nat.le_refl 7, rfl⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 7, rfl⟩))))))))))))
    | 7 =>
      rcases (envKissat8Param_defeqs_iff _ _ _ _ ret df).mp hd with h0 | rfl
      · exact hLift (ih (by omega) h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl 8, rfl⟩)))))))))))))
    | 8 =>
      rcases (envKissat9Param_defeqs_iff _ _ _ _ ret df).mp hd with h0 | rfl
      · exact hLift (ih (by omega) h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.le_refl 9, rfl⟩)))))))))))))
    | 9 => exact hLift (ih (by omega) ((envKissat10Param_defeqs_iff _ _ _ _ ret ret df).mp hd))
    | _ + 10 => omega

/-- Prefix `k ≥ 1` (`False`, `False.rec`) exact lookups. -/
theorem kissatPrefix_ge1_lookups {ret k : Nat} (h1 : 1 ≤ k) (hk : k ≤ 10) :
    (kissatPrefixEnv ret k).constants vNameFalse = some ⟨0, .sort .zero⟩ ∧
    (kissatPrefixEnv ret k).constants vNameFalse.mkRec = some ⟨1, falseRecTyK⟩ := by
  have hL := (kissatPrefixEnv_le_of_le ret h1 hk).1
  refine ⟨hL _ _ ?_, hL _ _ ?_⟩
  · change envKissat1.constants vNameFalse = _; rw [envKissat1_const_eq]; kp_ite
  · change envKissat1.constants vNameFalse.mkRec = _; rw [envKissat1_const_eq]; kp_ite

/-- Prefix `k ≥ 2` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, 2 iota rules) exact lookups. -/
theorem kissatPrefix_ge2_lookups {ret k : Nat} (h2 : 2 ≤ k) (hk : k ≤ 10) :
    (kissatPrefixEnv ret k).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    (kissatPrefixEnv ret k).constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    (kissatPrefixEnv ret k).constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    (kissatPrefixEnv ret k).constants vNameNat.mkRec = some ⟨1, natRecTyK⟩ ∧
    (kissatPrefixEnv ret k).defeqs natIotaZeroDfK ∧
    (kissatPrefixEnv ret k).defeqs natIotaSuccDfK := by
  have hL := kissatPrefixEnv_le_of_le ret h2 hk
  refine ⟨hL.1 _ _ ?_, hL.1 _ _ ?_, hL.1 _ _ ?_, hL.1 _ _ ?_, hL.2 _ ?_, hL.2 _ ?_⟩
  · change envKissat2.constants vNameNat = _; rw [envKissat2_const_eq]; kp_ite
  · change envKissat2.constants vNameNatZero = _; rw [envKissat2_const_eq]; kp_ite
  · change envKissat2.constants vNameNatSucc = _; rw [envKissat2_const_eq]; kp_ite
  · change envKissat2.constants vNameNat.mkRec = _; rw [envKissat2_const_eq]; kp_ite
  · change envKissat2.defeqs _; rw [envKissat2_defeqs_iff]; exact Or.inl rfl
  · change envKissat2.defeqs _; rw [envKissat2_defeqs_iff]; exact Or.inr rfl

/-- Prefix `k ≥ 3` (`String` 1-field struct `GStruct1Env`) exact lookup bundle. -/
theorem kissatPrefix_ge3_structStr {ret k : Nat} (h3 : 3 ≤ k) (hk : k ≤ 10) :
    GStruct1Env (kissatPrefixBud ret k) (kissatPrefixEnv ret k) vNameString vNameStringMk := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  obtain ⟨hN, _, hS, _, _, _⟩ := kissatPrefix_ge2_lookups (by omega : 2 ≤ k) hk
  have hL := kissatPrefixEnv_le_of_le ret h3 hk
  have hStr : (kissatPrefixEnv ret k).constants vNameString = some ⟨0, .sort (.succ .zero)⟩ :=
    hL.1 _ _ (by change envKissat3.constants vNameString = _; rw [envKissat3_const_eq]; kp_ite)
  have hSmk : (kissatPrefixEnv ret k).constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ :=
    hL.1 _ _ (by change envKissat3.constants vNameStringMk = _; rw [envKissat3_const_eq]; kp_ite)
  have hStrR : (kissatPrefixEnv ret k).constants vNameString.mkRec =
      some ⟨1, struct1RecTyK vNameString vNameStringMk⟩ :=
    hL.1 _ _ (by
      change envKissat3.constants vNameString.mkRec = _; rw [envKissat3_const_eq]; kp_ite)
  have hdI : (kissatPrefixEnv ret k).defeqs (struct1IotaDfK vNameString vNameStringMk) :=
    hL.2 _ (by change envKissat3.defeqs _; rw [envKissat3_defeqs_iff]; grind)
  have hdE : (kissatPrefixEnv ret k).defeqs (struct1EtaDfK vNameString vNameStringMk) :=
    hL.2 _ (by change envKissat3.defeqs _; rw [envKissat3_defeqs_iff]; grind)
  have hdP : (kissatPrefixEnv ret k).defeqs (struct1ProjRedDfK vNameString vNameStringMk) :=
    hL.2 _ (by change envKissat3.defeqs _; rw [envKissat3_defeqs_iff]; grind)
  exact ⟨hN, hS, hStr, hSmk, hStrR, hdI, hdE, hdP,
    kissatPrefix_okC hk hN hB.hokN, kissatPrefix_okC hk hS hB.hokS,
    kissatPrefix_okC hk hStr hB.hokStr, kissatPrefix_okC hk hSmk hB.hokSmk,
    kissatPrefix_okC hk hStrR hB.hokStrR1, kissatPrefix_okD hk hdE hB.hokStrEta,
    kissatPrefix_okD hk hdP hB.hokStrPR⟩

/-- Prefix `k ≥ 4` (`UInt64` + `vUInt64DfW`) exact lookups. -/
theorem kissatPrefix_ge4_u64 {ret k : Nat} (h4 : 4 ≤ k) (hk : k ≤ 10) :
    (kissatPrefixEnv ret k).constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
    (kissatPrefixEnv ret k).defeqs vUInt64DfW := by
  have hL := kissatPrefixEnv_le_of_le ret h4 hk
  refine ⟨hL.1 _ _ ?_, hL.2 _ ?_⟩
  · change envKissat4.constants vNameUInt64W = _; rw [envKissat4_const_eq]; kp_ite
  · change envKissat4.defeqs _; rw [envKissat4_defeqs_iff]; exact Or.inr rfl

/-- Prefix `k ≥ 5` (`ByteArray` 1-field struct `GStruct1Env`) exact lookup bundle. -/
theorem kissatPrefix_ge5_structBA {ret k : Nat} (h5 : 5 ≤ k) (hk : k ≤ 10) :
    GStruct1Env (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      vNameByteArray vNameByteArrayMk := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  obtain ⟨hN, _, hS, _, _, _⟩ := kissatPrefix_ge2_lookups (by omega : 2 ≤ k) hk
  have hL := kissatPrefixEnv_le_of_le ret h5 hk
  have hBA : (kissatPrefixEnv ret k).constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ :=
    hL.1 _ _ (by change envKissat5.constants vNameByteArray = _; rw [envKissat5_const_eq]; kp_ite)
  have hBAmk : (kissatPrefixEnv ret k).constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ :=
    hL.1 _ _ (by change envKissat5.constants vNameByteArrayMk = _; rw [envKissat5_const_eq]; kp_ite)
  have hBAR : (kissatPrefixEnv ret k).constants vNameByteArray.mkRec =
      some ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩ :=
    hL.1 _ _ (by
      change envKissat5.constants vNameByteArray.mkRec = _; rw [envKissat5_const_eq]; kp_ite)
  have hdI : (kissatPrefixEnv ret k).defeqs (struct1IotaDfK vNameByteArray vNameByteArrayMk) :=
    hL.2 _ (by change envKissat5.defeqs _; rw [envKissat5_defeqs_iff]; grind)
  have hdE : (kissatPrefixEnv ret k).defeqs (struct1EtaDfK vNameByteArray vNameByteArrayMk) :=
    hL.2 _ (by change envKissat5.defeqs _; rw [envKissat5_defeqs_iff]; grind)
  have hdP : (kissatPrefixEnv ret k).defeqs (struct1ProjRedDfK vNameByteArray vNameByteArrayMk) :=
    hL.2 _ (by change envKissat5.defeqs _; rw [envKissat5_defeqs_iff]; grind)
  exact ⟨hN, hS, hBA, hBAmk, hBAR, hdI, hdE, hdP,
    kissatPrefix_okC hk hN hB.hokN, kissatPrefix_okC hk hS hB.hokS,
    kissatPrefix_okC hk hBA hB.hokBA, kissatPrefix_okC hk hBAmk hB.hokBAmk,
    kissatPrefix_okC hk hBAR hB.hokBAR1, kissatPrefix_okD hk hdE hB.hokBAEta,
    kissatPrefix_okD hk hdP hB.hokBAPR⟩

/-- Prefix `k ≥ 6` (`Eq`, `Eq.refl`, `Eq.rec`, iota + K) exact `GEqEnv` bundle. -/
theorem kissatPrefix_ge6_eq {ret k : Nat} (h6 : 6 ≤ k) (hk : k ≤ 10) :
    GEqEnv (kissatPrefixEnv ret k) := by
  have hL := kissatPrefixEnv_le_of_le ret h6 hk
  refine ⟨hL.1 _ _ ?_, hL.1 _ _ ?_, hL.1 _ _ ?_, hL.2 _ ?_, hL.2 _ ?_⟩
  · change envKissat6.constants vNameEq = _; rw [envKissat6_const_eq]; kp_ite
  · change envKissat6.constants vNameEqRefl = _; rw [envKissat6_const_eq]; kp_ite
  · change envKissat6.constants vNameEq.mkRec = _; rw [envKissat6_const_eq]; kp_ite
  · change envKissat6.defeqs _; rw [envKissat6_defeqs_iff]; grind
  · change envKissat6.defeqs _; rw [envKissat6_defeqs_iff]; grind

/-- Prefix `k ≥ 7` (`NativeBinWp`, `mk_bv_unsat`, `rec`, iota + K) exact `GWpEnv` bundle. -/
theorem kissatPrefix_ge7_wp {ret k : Nat} (h7 : 7 ≤ k) (hk : k ≤ 10) :
    GWpEnv (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hStr := kissatPrefix_ge3_structStr (ret := ret) (by omega) hk
  have hBA := kissatPrefix_ge5_structBA (ret := ret) (by omega) hk
  obtain ⟨_, hZ, _, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) (by omega) hk
  obtain ⟨hU, hdU⟩ := kissatPrefix_ge4_u64 (ret := ret) (by omega) hk
  have hL := kissatPrefixEnv_le_of_le ret h7 hk
  have hWp : (kissatPrefixEnv ret k).constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ :=
    hL.1 _ _ (by
      change envKissat7.constants vNameNativeBinWp = _
      rw [envKissat7, envKissat7Param_const_eq]; kp_ite)
  have hWpC : (kissatPrefixEnv ret k).constants vNameNativeBinWpCtor =
      some ⟨0, wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩ :=
    hL.1 _ _ (by
      change envKissat7.constants vNameNativeBinWpCtor = _
      rw [envKissat7, envKissat7Param_const_eq]; kp_ite)
  have hWpR : (kissatPrefixEnv ret k).constants vNameNativeBinWp.mkRec =
      some ⟨1, wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩ :=
    hL.1 _ _ (by
      change envKissat7.constants vNameNativeBinWp.mkRec = _
      rw [envKissat7, envKissat7Param_const_eq]; kp_ite)
  have hdI : (kissatPrefixEnv ret k).defeqs
      (wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) :=
    hL.2 _ (by change envKissat7.defeqs _; rw [envKissat7, envKissat7Param_defeqs_iff]; grind)
  have hdK : (kissatPrefixEnv ret k).defeqs
      (wpKDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) :=
    hL.2 _ (by change envKissat7.defeqs _; rw [envKissat7, envKissat7Param_defeqs_iff]; grind)
  exact ⟨hStr, hBA, hZ, kissatPrefix_okC hk hZ hB.hokZ, hU, hdU,
    kissatPrefix_okC hk hU hB.hokU, kissatPrefix_okD hk hdU hB.hokDU,
    hWp, hWpC, hWpR, hdI, hdK,
    kissatPrefix_okC hk hWp hB.hokWp, kissatPrefix_okC hk hWpC hB.hokWpCtor⟩

/-- Prefix `k ≥ 8` (`evalNativeBinRc` + `vEvalBinDf ret`) exact lookups. -/
theorem kissatPrefix_ge8_evalBin {ret k : Nat} (h8 : 8 ≤ k) (hk : k ≤ 10) :
    (kissatPrefixEnv ret k).constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ ∧
    (kissatPrefixEnv ret k).defeqs (vEvalBinDf ret) := by
  have hL := kissatPrefixEnv_le_of_le ret h8 hk
  refine ⟨hL.1 _ _ ?_, hL.2 _ ?_⟩
  · change (envKissat8Param _ _ _ _ ret).constants vNameEvalNativeBinRc = _
    rw [envKissat8Param_const_eq]; simp
  · change (envKissat8Param _ _ _ _ ret).defeqs _
    rw [envKissat8Param_defeqs_iff]; exact Or.inr rfl

/-- Prefix `k ≥ 9` (`bvSolveRc` + `vBvSolveDf kissatSymNat`) exact lookups. -/
theorem kissatPrefix_ge9_bvSolve {ret k : Nat} (h9 : 9 ≤ k) (hk : k ≤ 10) :
    (kissatPrefixEnv ret k).constants vNameBvSolveRc = some ⟨0, vBvSolveTy kissatSymNat⟩ ∧
    (kissatPrefixEnv ret k).defeqs (vBvSolveDf kissatSymNat) := by
  have hL := kissatPrefixEnv_le_of_le ret h9 hk
  refine ⟨hL.1 _ _ ?_, hL.2 _ ?_⟩
  · change (envKissat9Param _ _ _ _ ret).constants vNameBvSolveRc = _
    rw [envKissat9Param_const_eq]; simp
  · change (envKissat9Param _ _ _ _ ret).defeqs _
    rw [envKissat9Param_defeqs_iff]; exact Or.inr rfl

/-! ## 2. Unified `GEnvModel boundedHierarchy8` Across ALL 11 Prefixes (`k = 0..10`) -/

/-- Parameterized 22-constant glued valuation for any Kissat prefix `(bud, env)` and `ret`. -/
@[expose] noncomputable def gKissatPrefixM {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) (ret : Nat) :
    VName → List VLevel → H.Val :=
  fun c ls =>
    if c = vNameKissatUnsatOk then H.empty
    else if c = vNameBvSolveRc then gBvSolveVal H bud env U v kissatSymNat ret
    else if c = vNameEvalNativeBinRc then gEvalBinVal H bud env U v ret
    else if c = vNameNativeBinWp.mkRec then
      gWpRecVal H bud env U v kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
        (ls.getD 0 .zero)
    else if c = vNameNativeBinWpCtor then H.empty
    else if c = vNameNativeBinWp then gWpVal H bud env U v
    else if c = vNameEq.mkRec then gEqRecVal H bud env U v (ls.getD 0 .zero) (ls.getD 1 .zero)
    else if c = vNameEqRefl then gEqReflVal H bud env U v (ls.getD 0 .zero)
    else if c = vNameEq then gEqVal H bud env U v (ls.getD 0 .zero)
    else if c = vNameByteArray.mkRec then
      gStruct1RecVal H bud env U v 6 vNameByteArray (ls.getD 0 .zero)
    else if c = vNameByteArrayMk then gStruct1CtorVal H bud env U v
    else if c = vNameByteArray then gBATy H bud env U v
    else if c = vNameUInt64W then gNatType H bud env U v
    else if c = vNameString.mkRec then
      gStruct1RecVal H bud env U v 5 vNameString (ls.getD 0 .zero)
    else if c = vNameStringMk then gStruct1CtorVal H bud env U v
    else if c = vNameString then gStrTy H bud env U v
    else if c = vNameNat.mkRec then gNatRecVal H bud env U v (ls.getD 0 .zero)
    else if c = vNameNatSucc then gNatSuccVal H bud env U v
    else if c = vNameNatZero then gNatZero H
    else if c = vNameNat then gNatType H bud env U v
    else if c = vNameFalse.mkRec then gFalseRecVal H bud env U v (ls.getD 0 .zero)
    else if c = vNameFalse then gFalseType H bud env U v
    else H.empty

private theorem gEnvModel_kissatPrefix_aux (H : SemHierarchy InBound8)
    (ret k : Nat) (hk : k ≤ 10) (U : Nat) (v : Nat → Nat) (hvPos : ∀ i < U, 1 ≤ v i) :
    GEnvModel H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v
      (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret) := by
  let bud := kissatPrefixBud ret k
  let env := kissatPrefixEnv ret k
  let M := gKissatPrefixM H bud env U v ret
  have hcl : env.Closed := kissatPrefixEnv_closed ret k
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hMF : ∀ ls, M vNameFalse ls = gFalseType H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMFR : ∀ l, M vNameFalse.mkRec [l] = gFalseRecVal H bud env U v l := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMN : ∀ ls, M vNameNat ls = gNatType H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMZ : ∀ ls, M vNameNatZero ls = gNatZero H := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMS : ∀ ls, M vNameNatSucc ls = gNatSuccVal H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMNR : ∀ l, M vNameNat.mkRec [l] = gNatRecVal H bud env U v l := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMStr : ∀ ls, M vNameString ls = gStrTy H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMSmk : ∀ ls, M vNameStringMk ls = gStruct1CtorVal H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMStrR : ∀ l, M vNameString.mkRec [l] = gStruct1RecVal H bud env U v 5 vNameString l :=
    fun _ => by unfold M gKissatPrefixM; kp_ite
  have hMU : ∀ ls, M vNameUInt64W ls = gNatType H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMBA : ∀ ls, M vNameByteArray ls = gBATy H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMBmk : ∀ ls, M vNameByteArrayMk ls = gStruct1CtorVal H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMBAR : ∀ l, M vNameByteArray.mkRec [l] = gStruct1RecVal H bud env U v 6 vNameByteArray l :=
    fun _ => by unfold M gKissatPrefixM; kp_ite
  have hMEq : ∀ l, M vNameEq [l] = gEqVal H bud env U v l := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMEqR : ∀ l, M vNameEqRefl [l] = gEqReflVal H bud env U v l := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMEqRec : ∀ u l, M vNameEq.mkRec [u, l] = gEqRecVal H bud env U v u l := fun _ _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMWp : ∀ ls, M vNameNativeBinWp ls = gWpVal H bud env U v := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMWpC : ∀ ls, M vNameNativeBinWpCtor ls = H.empty := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMWpR : ∀ l, M vNameNativeBinWp.mkRec [l] =
      gWpRecVal H bud env U v kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap l :=
    fun _ => by unfold M gKissatPrefixM; kp_ite
  have hMEv : ∀ ls, M vNameEvalNativeBinRc ls = gEvalBinVal H bud env U v ret := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMBv : ∀ ls, M vNameBvSolveRc ls = gBvSolveVal H bud env U v kissatSymNat ret := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  have hMThm : ∀ ls, M vNameKissatUnsatOk ls = H.empty := fun _ => by
    unfold M gKissatPrefixM; kp_ite
  constructor
  · intro c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok
    rcases kissatPrefixEnv_const_cases hk hc with
      ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hk7, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨_, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ | ⟨hk5, rfl, rfl⟩ |
      ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hk3, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨_, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨hk1, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      change M _ _ = M _ _; rw [hMWpR, hMWpR]
      exact gWpRecVal_congr H bud env U v hcl hvPos hWpE hB.hB2 (hw1 l1 (by simp))
        (hw2 l2 (by simp)) heql (hB.hWpRecC _ hok10).1 hok
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | nil => cases hl1 | cons u1 t1 =>
      cases t1 with | nil => cases hl1 | cons l1 t1' =>
      cases t1' with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons u2 t2 =>
      cases t2 with | nil => cases hl2 | cons l2 t2' =>
      cases t2' with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons hequ heqt => cases heqt with | cons heql _ =>
      have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      obtain ⟨hBuS, hBlS, hokEq10, hokRefl10, _⟩ := hB.hEqRecC _ _ hok10
      change M _ _ = M _ _; rw [hMEqRec, hMEqRec]
      exact gEqRecVal_congr H bud env U v hcl hvPos hEqE (hw1 u1 (by simp)) (hw2 u2 (by simp)) hequ
        (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql hBuS hBlS
        (kissatPrefix_okC hk hEqE.hcEq hokEq10) (kissatPrefix_okC hk hEqE.hcRefl hokRefl10) hok
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok10
      change M _ _ = M _ _; rw [hMEqR, hMEqR]
      exact gEqReflVal_congr H bud env U v (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql
        (H.inBound_down (Nat.le_succ _) (hB.hEqReflC _ hok10).1)
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok10
      change M _ _ = M _ _; rw [hMEq, hMEq]
      exact gEqVal_congr H bud env U v (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql
        (H.inBound_down (Nat.le_succ _) (hB.hEqC _ hok10))
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok10
      change M _ _ = M _ _; rw [hMBAR, hMBAR]
      exact gStruct1RecVal_congr H bud env U v 6 vNameByteArray (hw1 l1 (by simp))
        (hw2 l2 (by simp)) heql (H.inBound_down (Nat.le_succ _) (hB.hBARec _ hok10).1)
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok10
      change M _ _ = M _ _; rw [hMStrR, hMStrR]
      exact gStruct1RecVal_congr H bud env U v 5 vNameString (hw1 l1 (by simp))
        (hw2 l2 (by simp)) heql (H.inBound_down (Nat.le_succ _) (hB.hStrRec _ hok10).1)
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      obtain ⟨hN, hZ, hS, hNR, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) hk2 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      change M _ _ = M _ _; rw [hMNR, hMNR]
      exact gNatRecVal_congr H bud env U v hcl hvPos hN hZ hS hNR
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hZ hB.hokZ)
        (kissatPrefix_okC hk hS hB.hokS) (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql
        (hB.hNRec _ hok10).1 hok
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      obtain ⟨hF, hFR⟩ := kissatPrefix_ge1_lookups (ret := ret) hk1 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      change M _ _ = M _ _; rw [hMFR, hMFR]
      exact gFalseRecVal_congr H bud env U v hcl hvPos hF hFR (kissatPrefix_okC hk hF hB.hokF)
        (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql (hB.hFRec _ hok10) hok
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil => rfl
  · intro c ci ls hc hl hw hok
    rcases kissatPrefixEnv_const_cases hk hc with
      ⟨hk10, rfl, rfl⟩ | ⟨hk9, rfl, rfl⟩ | ⟨hk8, rfl, rfl⟩ | ⟨hk7, rfl, rfl⟩ | ⟨hk7, rfl, rfl⟩ |
      ⟨hk7, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ | ⟨hk5, rfl, rfl⟩ |
      ⟨hk5, rfl, rfl⟩ | ⟨hk5, rfl, rfl⟩ | ⟨hk4, rfl, rfl⟩ | ⟨hk3, rfl, rfl⟩ | ⟨hk3, rfl, rfl⟩ |
      ⟨hk3, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ |
      ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩
    · cases ls with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
      have hEqE := kissatPrefix_ge6_eq (ret := ret) (by omega) hk
      obtain ⟨hcEv, hdEv⟩ := kissatPrefix_ge8_evalBin (ret := ret) (by omega) hk
      exact gThm_const_ok H bud env U v hcl hvPos hWpE hEqE
        (kissatPrefix_okC hk hEqE.hcEq hB.hokEq1) hcEv hdEv
        (kissatPrefix_okC hk hcEv hB.hokEv) (kissatPrefix_okD hk hdEv hB.hokDEv) hc hok
        (hMN []) (hMZ []) (hMS []) (hMStr []) (hMSmk []) (hMU []) (hMBA [])
        (hMBmk []) (hMEq _) (hMWp []) (hMWpC []) (hMEv []) (hMThm []) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
      obtain ⟨hcEv, hdEv⟩ := kissatPrefix_ge8_evalBin (ret := ret) (by omega) hk
      obtain ⟨hcBv, hdBv⟩ := kissatPrefix_ge9_bvSolve (ret := ret) hk9 hk
      exact (gBvSolve_const_and_defeq_ok H bud env U v hcl hvPos hWpE hcEv hdEv
        (kissatPrefix_okC hk hcEv hB.hokEv) (kissatPrefix_okD hk hdEv hB.hokDEv) hcBv hdBv
        (kissatPrefix_okC hk hcBv hB.hokBv) (kissatPrefix_okD hk hdBv hB.hokDBv)
        (hMN []) (hMZ []) (hMS []) (hMStr []) (hMSmk []) (hMU []) (hMBA [])
        (hMWp []) (hMEv []) (hMBv []) hB.hB2).1
    · cases ls with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
      obtain ⟨hcEv, hdEv⟩ := kissatPrefix_ge8_evalBin (ret := ret) hk8 hk
      exact (gEvalBin_const_and_defeq_ok H bud env U v hcl hvPos hWpE hcEv hdEv
        (kissatPrefix_okC hk hcEv hB.hokEv) (kissatPrefix_okD hk hdEv hB.hokDEv)
        (hMN []) (hMZ []) (hMS []) (hMStr []) (hMU []) (hMBA []) (hMWp []) (hMEv []) hB.hB2).1
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gWpRec_const_ok H bud env U v hcl hvPos hWpE (hMN []) (hMZ []) (hMS []) (hMStr [])
        (hMSmk []) (hMU []) (hMBA []) (hMBmk []) (hMWp []) (hMWpC []) hB.hB2 (hw l (by simp))
        (hB.hWpRecC _ hok10).1 hok (kissatPrefix_okD hk hWpE.hdK (hB.hWpRecC _ hok10).2)
        (hMWpR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
      exact gWpCtor_const_ok H bud env U v hcl hWpE (hMZ []) (hMS []) (hMSmk []) (hMBmk [])
        (hMWp []) (hMWpC [])
    · cases ls with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
      exact gWp_const_ok H bud env U v hcl hvPos hWpE (hMN []) (hMStr []) (hMU []) (hMBA [])
        (hMWp []) hB.hB2
    · cases ls with | nil => cases hl | cons u t =>
      cases t with | nil => cases hl | cons l t' => cases t' with | cons _ _ => cases hl | nil =>
      have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      obtain ⟨hBuS, hBlS, hokEq10, hokRefl10, hokK10⟩ := hB.hEqRecC _ _ hok10
      exact gEqRec_const_ok H bud env U v hcl hvPos hEqE (hw u (by simp)) (hw l (by simp))
        hBuS hBlS (kissatPrefix_okC hk hEqE.hcEq hokEq10)
        (kissatPrefix_okC hk hEqE.hcRefl hokRefl10) hok
        (kissatPrefix_okD hk hEqE.hdK hokK10) (hMEq l) (hMEqR l) (hMEqRec u l)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gEqRefl_const_ok H bud env U v hcl hvPos hEqE (hw l (by simp))
        (hB.hEqReflC _ hok10).1 (kissatPrefix_okC hk hEqE.hcEq (hB.hEqReflC _ hok10).2) hok
        (hMEq l) (hMEqR l)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gEq_const_ok H bud env U v hcl hvPos hEqE (hw l (by simp))
        (hB.hEqC _ hok10) hok (hMEq l)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gStruct1Rec_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hBA
        (hMN []) (hMBA []) (hMBmk []) hB.hB2 (hw l (by simp)) (hB.hBARec _ hok10).1 hok
        (kissatPrefix_okD hk hBA.hdIota (hB.hBARec _ hok10).2) (hMBAR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
      exact gStruct1Ctor_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hBA
        (hMN []) (hMBA []) (hMBmk []) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hBA
        (hMBA []) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, _, hS, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) (by omega) hk
      obtain ⟨_, hdU⟩ := kissatPrefix_ge4_u64 (ret := ret) hk4 hk
      exact gUInt64_const_ok H bud env U v hcl hvPos hN hS hdU
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hS hB.hokS)
        (kissatPrefix_okD hk hdU hB.hokDU) (hMN []) (hMU []) hB.hB2
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gStruct1Rec_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hStr
        (hMN []) (hMStr []) (hMSmk []) hB.hB2 (hw l (by simp)) (hB.hStrRec _ hok10).1 hok
        (kissatPrefix_okD hk hStr.hdIota (hB.hStrRec _ hok10).2) (hMStrR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
      exact gStruct1Ctor_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hStr
        (hMN []) (hMStr []) (hMSmk []) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hStr
        (hMStr []) hB.hB2
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, hZ, hS, hNR, hdNZ, hdNS⟩ := kissatPrefix_ge2_lookups (ret := ret) hk2 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gNatRec_const_ok H bud env U v hcl hvPos hN hZ hS hNR hdNZ hdNS
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hZ hB.hokZ)
        (kissatPrefix_okC hk hS hB.hokS) (hMN []) (hMZ []) (hMS []) hB.hB2 (hw l (by simp))
        (hB.hNRec _ hok10).1 hok
        (kissatPrefix_okD hk hdNZ (hB.hNRec _ hok10).2.1)
        (kissatPrefix_okD hk hdNS (hB.hNRec _ hok10).2.2) (hMNR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, _, hS, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) hk2 hk
      exact gNatSucc_const_ok H bud env U v hcl hvPos hN hS
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hS hB.hokS)
        (hMN []) (hMS []) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, hZ, hS, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) hk2 hk
      exact gNatZero_const_ok H bud env U v hcl hN hZ hS
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hZ hB.hokZ)
        (kissatPrefix_okC hk hS hB.hokS) (hMN []) (hMZ [])
    · cases ls with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, _, hS, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) hk2 hk
      exact gNat_const_ok H bud env U v hcl hvPos hN hS
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hS hB.hokS) (hMN []) hB.hB2
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      obtain ⟨hF, hFR⟩ := kissatPrefix_ge1_lookups (ret := ret) hk1 hk
      have hok10 := kissatPrefix_okC_to10 hk hc hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gFalseRec_const_ok H bud env U v hcl hvPos hF hFR (kissatPrefix_okC hk hF hB.hokF)
        (hMF []) (hw l (by simp)) (hB.hFRec _ hok10) hok (hMFR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      obtain ⟨hF, _⟩ := kissatPrefix_ge1_lookups (ret := ret) hk1 hk
      exact gFalse_const_ok H bud env U v hcl hvPos hF (kissatPrefix_okC hk hF hB.hokF) (hMF [])
  · intro df ls hdf hl hw hok
    rcases kissatPrefixEnv_defeqs_cases hk hdf with
      ⟨hk2, rfl⟩ | ⟨hk2, rfl⟩ | ⟨hk3, rfl⟩ | ⟨hk3, rfl⟩ | ⟨hk3, rfl⟩ | ⟨hk4, rfl⟩ |
      ⟨hk5, rfl⟩ | ⟨hk5, rfl⟩ | ⟨hk5, rfl⟩ | ⟨hk6, rfl⟩ | ⟨hk6, rfl⟩ | ⟨hk7, rfl⟩ |
      ⟨hk7, rfl⟩ | ⟨hk8, rfl⟩ | ⟨hk9, rfl⟩
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, hZ, hS, hNR, hdNZ, hdNS⟩ := kissatPrefix_ge2_lookups (ret := ret) hk2 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      obtain ⟨hBs, hokR10, hokS10⟩ := hB.hNIotaZ _ hok10
      exact gNat_iotaZero_defeq_ok H bud env U v hcl hvPos hN hZ hS hNR hdNZ hdNS
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hZ hB.hokZ)
        (kissatPrefix_okC hk hS hB.hokS) (hMN []) (hMZ []) (hMS []) hB.hB2 (hw l (by simp)) hBs
        (kissatPrefix_okC hk hNR hokR10) hok (kissatPrefix_okD hk hdNS hokS10) (hMNR l)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, hZ, hS, hNR, hdNZ, hdNS⟩ := kissatPrefix_ge2_lookups (ret := ret) hk2 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      obtain ⟨hBs, hokR10, hokZ10⟩ := hB.hNIotaS _ hok10
      exact gNat_iotaSucc_defeq_ok H bud env U v hcl hvPos hN hZ hS hNR hdNZ hdNS
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hZ hB.hokZ)
        (kissatPrefix_okC hk hS hB.hokS) (hMN []) (hMZ []) (hMS []) hB.hB2 (hw l (by simp)) hBs
        (kissatPrefix_okC hk hNR hokR10) (kissatPrefix_okD hk hdNZ hokZ10) hok (hMNR l)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gStruct1_iota_defeq_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hStr
        (hMN []) (hMStr []) (hMSmk []) hB.hB2 (hw l (by simp)) (hB.hStrIota _ hok10).1 hok
        (hMStrR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
      exact gStruct1_eta_defeq_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hStr
        (hMN []) (hMStr []) (hMSmk []) (hMStrR (.succ .zero)) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
      exact gStruct1_projRed_defeq_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hStr
        (hMN []) (hMStr []) (hMSmk []) (hMStrR (.succ .zero)) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      obtain ⟨hN, _, hS, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) (by omega) hk
      obtain ⟨hU, hdU⟩ := kissatPrefix_ge4_u64 (ret := ret) hk4 hk
      exact gUInt64_defeq_ok H bud env U v hcl hvPos hN hS hU hdU
        (kissatPrefix_okC hk hN hB.hokN) (kissatPrefix_okC hk hS hB.hokS)
        (kissatPrefix_okC hk hU hB.hokU) (kissatPrefix_okD hk hdU hB.hokDU)
        (hMN []) (hMU []) hB.hB2
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gStruct1_iota_defeq_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hBA
        (hMN []) (hMBA []) (hMBmk []) hB.hB2 (hw l (by simp)) (hB.hBAIota _ hok10).1 hok
        (hMBAR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
      exact gStruct1_eta_defeq_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hBA
        (hMN []) (hMBA []) (hMBmk []) (hMBAR (.succ .zero)) hB.hB2
    · cases ls with | cons _ _ => cases hl | nil =>
      have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
      exact gStruct1_projRed_defeq_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hBA
        (hMN []) (hMBA []) (hMBmk []) (hMBAR (.succ .zero)) hB.hB2
    · cases ls with | nil => cases hl | cons u t =>
      cases t with | nil => cases hl | cons l t' => cases t' with | cons _ _ => cases hl | nil =>
      have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      obtain ⟨hBuS, hBlS, hokEq10, hokRefl10, _⟩ := hB.hEqIota _ _ hok10
      exact gEq_iota_defeq_ok H bud env U v hcl hvPos hEqE (hw u (by simp)) (hw l (by simp))
        hBuS hBlS (kissatPrefix_okC hk hEqE.hcEq hokEq10)
        (kissatPrefix_okC hk hEqE.hcRefl hokRefl10) hok (hMEq l) (hMEqR l) (hMEqRec u l)
    · cases ls with | nil => cases hl | cons u t =>
      cases t with | nil => cases hl | cons l t' => cases t' with | cons _ _ => cases hl | nil =>
      have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      obtain ⟨hBuS, hBlS, hokEq10, hokRefl10, hokRec10⟩ := hB.hEqK _ _ hok10
      exact gEq_k_defeq_ok H bud env U v hcl hvPos hEqE (hw u (by simp)) (hw l (by simp))
        hBuS hBlS (kissatPrefix_okC hk hEqE.hcEq hokEq10)
        (kissatPrefix_okC hk hEqE.hcRefl hokRefl10) (kissatPrefix_okC hk hEqE.hcRec hokRec10) hok
        (hMEq l) (hMEqR l) (hMEqRec u l)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gWp_iota_defeq_ok H bud env U v hcl hvPos hWpE (hMN []) (hMZ []) (hMS []) (hMStr [])
        (hMSmk []) (hMU []) (hMBA []) (hMBmk []) (hMWp []) (hMWpC []) hB.hB2 (hw l (by simp))
        (hB.hWpIota _ hok10).1 hok (hMWpR l)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
      have hok10 := kissatPrefix_okD_to10 hk hdf hok
      simp only [List.map_cons, List.map_nil] at hok hok10
      exact gWp_k_defeq_ok H bud env U v hcl hvPos hWpE (hMN []) (hMZ []) (hMS []) (hMStr [])
        (hMSmk []) (hMU []) (hMBA []) (hMBmk []) (hMWp []) (hMWpC []) hB.hB2 (hw l (by simp))
        (hB.hWpK _ hok10).1 (kissatPrefix_okC hk hWpE.hcRec (hB.hWpK _ hok10).2) hok (hMWpR l)
    · cases ls with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
      obtain ⟨hcEv, hdEv⟩ := kissatPrefix_ge8_evalBin (ret := ret) hk8 hk
      exact (gEvalBin_const_and_defeq_ok H bud env U v hcl hvPos hWpE hcEv hdEv
        (kissatPrefix_okC hk hcEv hB.hokEv) (kissatPrefix_okD hk hdEv hB.hokDEv)
        (hMN []) (hMZ []) (hMS []) (hMStr []) (hMU []) (hMBA []) (hMWp []) (hMEv []) hB.hB2).2
    · cases ls with | cons _ _ => cases hl | nil =>
      have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
      obtain ⟨hcEv, hdEv⟩ := kissatPrefix_ge8_evalBin (ret := ret) (by omega) hk
      obtain ⟨hcBv, hdBv⟩ := kissatPrefix_ge9_bvSolve (ret := ret) hk9 hk
      exact (gBvSolve_const_and_defeq_ok H bud env U v hcl hvPos hWpE hcEv hdEv
        (kissatPrefix_okC hk hcEv hB.hokEv) (kissatPrefix_okD hk hdEv hB.hokDEv) hcBv hdBv
        (kissatPrefix_okC hk hcBv hB.hokBv) (kissatPrefix_okD hk hdBv hB.hokDBv)
        (hMN []) (hMZ []) (hMS []) (hMStr []) (hMSmk []) (hMU []) (hMBA [])
        (hMWp []) (hMEv []) (hMBv []) hB.hB2).2

/-- Full Kripke-glued `GEnvModel boundedHierarchy8` across ALL 11 prefixes `k = 0..10` for ANY
`ret : Nat` (covering BOTH `envKissat0..envKissat9ModeV` at `ret = 0` AND
`envKissat0..envKissat10` at `ret = 20`)! -/
theorem gEnvModel_kissatPrefix (ret k : Nat) (hk : k ≤ 10) (U : Nat) (v : Nat → Nat)
    (hvPos : ∀ i < U, 1 ≤ v i) :
    GEnvModel boundedHierarchy8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v
      (gKissatPrefixM boundedHierarchy8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
        U v ret) :=
  gEnvModel_kissatPrefix_aux boundedHierarchy8 ret k hk U v hvPos

/-! ## 3. Monotone Prefix→10 Lifting & Prefix Head Disjointness (`k = 0..10`) -/

/-- Lift any `IsDefEqCastB InBound8` derivation from prefix `k ≤ 10` to full `envKissat10Param`. -/
theorem isDefEqCastB_kissatPrefix_to_10 {ret k : Nat} (hk : k ≤ 10)
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) oc U v Γ e1 e2 A) :
    IsDefEqCastB InBound8
      (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret)
      (envKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret ret)
      oc U v Γ e1 e2 A :=
  isDefEqCastB_mono_env (kissatPrefixEnv_le_of_le ret hk (Nat.le_refl 10))
    (fun _ _ hc hok => (kissatPrefixBud_okConst_iff_10 ret k hk hc).mp hok)
    (fun _ _ hd hok => (kissatPrefixBud_okDefEq_iff_10 ret k hk hd).mp hok)
    (fun h => h) h

/-- Lift any `CtxWfCastB InBound8` from prefix `k ≤ 10` to full `envKissat10Param`. -/
theorem ctxWfCastB_kissatPrefix_to_10 {ret k : Nat} (hk : k ≤ 10)
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr}
    (hwf : CtxWfCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) oc U v Γ) :
    CtxWfCastB InBound8
      (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret)
      (envKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret ret)
      oc U v Γ := by
  induction hwf with
  | nil => exact .nil
  | cons hΓ hB hA ih => exact .cons ih hB (isDefEqCastB_kissatPrefix_to_10 hk hA)

/-- Head disjointness (`Π ≠ Ind`) across ALL 11 prefixes `k = 0..10` and any `ret`. -/
theorem pi_ind_disj_kissatPrefix {ret k : Nat} (hk : k ≤ 10) {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) {Γ : List VExpr} {e A B : VExpr} {I : VName}
    {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ)
    (hInd : ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      (kissatPrefixEnv ret k).constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hPi : HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hI : HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ e (VExpr.apps (.const I ls) args)) : False := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hSyn10 := defEqsSynInvB_kissat10Param boundedHierarchy8
    (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) hB
  obtain ⟨decl, d, hd, hNm, hcI⟩ := hInd
  exact pi_ind_disj_kissat10Param boundedHierarchy8
    (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret)
    U v hvPos hB hSyn10 (ctxWfCastB_kissatPrefix_to_10 hk hwf)
    ⟨decl, d, hd, hNm, (kissatPrefixEnv_le_of_le ret hk (Nat.le_refl 10)).1 _ _ hcI⟩
    (isDefEqCastB_kissatPrefix_to_10 hk hPi) (isDefEqCastB_kissatPrefix_to_10 hk hI)

/-- Head disjointness (`Sort ≠ Ind`) across ALL 11 prefixes `k = 0..10` and any `ret`. -/
theorem sort_ind_disj_kissatPrefix {ret k : Nat} (hk : k ≤ 10) {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) {Γ : List VExpr} {u' : VLevel} {I : VName}
    {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ)
    (hInd : ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      (kissatPrefixEnv ret k).constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hI : HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ (.sort u') (VExpr.apps (.const I ls) args)) : False := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hSyn10 := defEqsSynInvB_kissat10Param boundedHierarchy8
    (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret) hB
  obtain ⟨decl, d, hd, hNm, hcI⟩ := hInd
  exact sort_ind_disj_kissat10Param boundedHierarchy8
    (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret)
    U v hvPos hB hSyn10 (ctxWfCastB_kissatPrefix_to_10 hk hwf)
    ⟨decl, d, hd, hNm, (kissatPrefixEnv_le_of_le ret hk (Nat.le_refl 10)).1 _ _ hcI⟩
    (isDefEqCastB_kissatPrefix_to_10 hk hI)

/-- Vacuous `Quot` injectivity (`¬ QuotInitialized`) across ALL 11 prefixes `k = 0..10`. -/
theorem quot_inj_kissatPrefix {ret k : Nat} (hk : k ≤ 10) (U : Nat) (v : Nat → Nat)
    {Γ : List VExpr} {u1 u2 : VLevel} {α1 α2 r1 r2 : VExpr}
    (hQ : QuotInitialized (kissatPrefixEnv ret k)) :
    u1.Equiv u2 ∧
    IsDefEqCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
    IsDefEqCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ r1 r2
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) := by
  have hQ10 : QuotInitialized
      (envKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret ret) := by
    have hL := kissatPrefixEnv_le_of_le ret hk (Nat.le_refl 10)
    exact ⟨hL.1 _ _ hQ.1, hL.1 _ _ hQ.2.1, hL.1 _ _ hQ.2.2.1, hL.1 _ _ hQ.2.2.2.1,
      hL.2 _ hQ.2.2.2.2.1, hL.2 _ hQ.2.2.2.2.2⟩
  exact False.elim (by
    have h := (quot_inj_kissat10Param (InBound := InBound8)
      (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret)
      U v (Γ := []) (u1 := .zero) (u2 := .succ .zero)
      (α1 := .sort .zero) (α2 := .sort .zero) (r1 := .sort .zero) (r2 := .sort .zero) hQ10).1
    have h0 : (0 : Nat) = 1 := h (fun _ => 0)
    omega)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 kissatPrefixEnv_closed
#assert_std3 kissatPrefix_okC
#assert_std3 kissatPrefix_okC_to10
#assert_std3 kissatPrefix_okD
#assert_std3 kissatPrefix_okD_to10
#assert_std3 kissatPrefixEnv_const_cases
#assert_std3 kissatPrefixEnv_defeqs_cases
#assert_std3 kissatPrefix_ge1_lookups
#assert_std3 kissatPrefix_ge2_lookups
#assert_std3 kissatPrefix_ge3_structStr
#assert_std3 kissatPrefix_ge4_u64
#assert_std3 kissatPrefix_ge5_structBA
#assert_std3 kissatPrefix_ge6_eq
#assert_std3 kissatPrefix_ge7_wp
#assert_std3 kissatPrefix_ge8_evalBin
#assert_std3 kissatPrefix_ge9_bvSolve
#assert_std3 gKissatPrefixM
#assert_std3 gEnvModel_kissatPrefix
#assert_std3 isDefEqCastB_kissatPrefix_to_10
#assert_std3 ctxWfCastB_kissatPrefix_to_10
#assert_std3 pi_ind_disj_kissatPrefix
#assert_std3 sort_ind_disj_kissatPrefix
#assert_std3 quot_inj_kissatPrefix

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
