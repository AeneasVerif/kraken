/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete `0`-Hypothesis Witnesses for `SfDeclLoopInvCastB7` & `sfUnivStepNativePostCastB`
(`SingleFile/UnivLoopCastB7Witness`)

Strictly architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) `0`-hypothesis (`isForall =
false`, `#eval`-verified) witnesses exercising `SfDeclLoopInvCastB7` (`WFStd3CastB7 ∧ TrEnvCastB7
∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`) across concrete finite `Mem 64`, `empty → myId`,
`empty → Eq → Quot → Nat` (`budNat7`), and `bs_kissat` prefix, projecting to
`sfUnivStepNativePostCastB` and `sfUnivNativePostCastB`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec
open Core.Name Core.Spec Env.Spec Env.Decl Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge
open Env.InductiveProofs
open Env.QuotProofs hiding SpecMono lkCps
open LeanKernel.Spec Spec.Cert Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound Spec.CallSafeAdequacy
open TypeChecker.EngineWpState
open Decode Kernel Wp KissatWitness FullWpPlain FullWpDefP0
open UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivHeapDen hiding LkHeapDen
open UnivCanonAxiomsWpBase UnivCanonAxiomsWp
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivTcFullCicSound
open UnivTcDefEqStructCastBWpBase
open UnivSingleFileTcBase UnivSingleFileDeclLoop UnivSingleFileTopWp
open UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivAddIndTotalSafeWitnessBase
open UnivMetaCicBase UnivMetaCicDepth UnivMetaCicCore UnivMetaCicWitness
open UnivMetaWhnfRecBase UnivMetaWhnfRecWitness
open UnivMetaWhnfRecWitnessPrelude
open UnivMetaIndPreserveBase UnivMetaIndPreserveInv
open UnivMetaIndPreserveDepth UnivMetaIndPreserveDepthInd
open UnivMetaIndPreserveStepCore UnivMetaIndPreserveStep
open UnivMetaIndPreserveWitnessHelpers hiding okLe5
open UnivMetaIndPreserveWitness
open UnivMetaCrNormSoundBase UnivMetaCrNormModels UnivMetaCrNormTop UnivMetaCrNormWitness
open UnivLoopCastB7Base UnivLoopCastB7ArenaCps UnivLoopCastB7ArenaDrivers UnivLoopCastB7Arena
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Arch-Free `#eval` Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLoopCastB7Witness leaked arch imports: {arch.toList}"

private theorem ul7w_emptyEnvMem_to_live {st : DecodeSt} {envPtr : BitVec 64} {m : Mem 64}
    (hne : envPtr ≠ 0#64) (h : LkDecodeEnvData.empty.mem st envPtr m) :
    lkEnvLiveMem st.1 envPtr {} m := by
  unfold LkDecodeEnvData.mem LkDecodeEnvData.empty at h
  rw [ite_eq_left rfl] at h
  obtain ⟨_, _, hFull⟩ := h
  refine ⟨hne, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 256#32, 0#32, [],
    by decide, rfl, rfl, (fun h0 => absurd rfl h0),
    (fun _ hm _ => False.elim (List.not_mem_nil hm)),
    (fun _ _ hf => by simp [LkEnv.find?] at hf), ?_⟩
  rw [ite_eq_left rfl, sep_emp]
  unfold lkEnvFullMem at hFull
  fperm hFull

private theorem ul7w_falseBytes : "False".toUTF8.toList = [70, 97, 108, 115, 101] := by
  rw [byteArray_toList_eq_data_toList]; decide

private theorem ul7w_witFalseNm_eq : witFalseIndType.name = lkFalseTypeW.name := by
  simp only [witFalseIndType, lkFalseTypeW, witIndName, lkNmFalseW, vNameToLkName, vNmFalse]

private theorem ul7w_falseDecl_eq_witness : vFalseDecl = vFalseDeclWitness := by
  simp only [vFalseDecl, vFalseDeclWitness, vNmFalse, vNameFalse, VName.mkStr1, ul7w_falseBytes]

private theorem ul7w_addInduct_witFalse :
    AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkEnvFalseW envKissat1 := by
  obtain ⟨h1, h2, vd, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nv_addInduct_false
  rw [envKissat1, ul7w_falseDecl_eq_witness]
  refine ⟨h1, h2, vd, h3, h4, h5, h6, h7, h8, h9, fun d lkIt vIt hd1 hd2 => ?_⟩
  cases d with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd1; subst hd1
    have h0 := h10 0 lkFalseTypeW vIt rfl hd2
    have hnm : witIndName = lkNmFalseW := ul7w_witFalseNm_eq
    simpa only [witFalseIndType, lkFalseTypeW, List.map_cons, List.map_nil, hnm] using h0
  | succ _ => simp at hd1

private theorem ul7w_dom_witFalse : AddInductDomainClosed {} lkEnvFalseW [witFalseIndType] := by
  intro nm ci hf
  rcases nv_false_induct_phase1_wfb8.2.2.1 nm ci hf with h0 | ⟨d, it, hget, hcase⟩
  · exact Or.inl h0
  · cases d with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hnm : witIndName = lkNmFalseW := ul7w_witFalseNm_eq
      exact Or.inr ⟨0, witFalseIndType, rfl,
        by simpa only [witFalseIndType, lkFalseTypeW, hnm] using hcase⟩
    | succ _ => simp at hget

private theorem ul7w_falseDecl_wf_empty : vFalseDecl.WF Spec.VEnv.empty := by
  rw [ul7w_falseDecl_eq_witness]
  exact vFalseDeclWitness_wf

private theorem ul7w_falseDecl_oc_eq :
    ocExtend (fun _ _ _ _ _ _ => False) (.induct vFalseDecl) = (fun _ _ _ _ _ _ => False) := by
  funext I np ni nf nrecs curIdx
  exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
    simp [vFalseDecl] at hts; subst hts; simp at hcs), Or.inl⟩

private theorem ul7w_eqDecl_oc_eq :
    ocExtend (fun _ _ _ _ _ _ => False) (.induct vEqDecl) = (fun _ _ _ _ _ _ => False) := by
  funext I np ni nf nrecs curIdx
  exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _, _, _, _, _, hlt, _⟩ => by
    simp [vEqDecl] at hts; subst hts; simp at hcs; subst hcs; exact absurd hlt (Nat.not_lt_zero _)),
    Or.inl⟩

private theorem ul7w_natDecl_oc_eq :
    ocExtend (fun _ _ _ _ _ _ => False) (.induct vNatDecl) = (fun _ _ _ _ _ _ => False) := by
  funext I np ni nf nrecs curIdx
  exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
    simp [vNatDecl] at hts; subst hts; simp at hcs), Or.inl⟩

private theorem ul7w_budMyIdOnly_ok_iff :
    (∀ k, budMyIdOnly.okConst vNameMyId [k] → InBound8 (k + 1) ∧ budMyIdOnly.okDefEq vMyIdDf [k]) ∧
    (∀ k, budMyIdOnly.okDefEq vMyIdDf [k] → InBound8 (k + 1) ∧ budMyIdOnly.okConst vNameMyId [k]) :=
  ⟨fun k h => ⟨by simp [InBound8]; have := h.2; simp at this; omega, ⟨rfl, h.2⟩⟩,
   fun k h => ⟨by simp [InBound8]; have := h.2; simp at this; omega, ⟨rfl, h.2⟩⟩⟩

private theorem ul7w_addDecl_myId_castB7 :
    AddDeclCastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      (.defn vNameMyId 1 vMyIdTy vMyIdVal) budMyIdOnly budMyIdOnly envMyIdOnly := by
  have htyU : vMyIdTy.hasConst (fun n => (Spec.VEnv.empty.constants n).isNone) = false := by
    simp [vMyIdTy, VExpr.hasConst]
  have hvalU : vMyIdVal.hasConst (fun n => (Spec.VEnv.empty.constants n).isNone) = false := by
    simp [vMyIdVal, VExpr.hasConst]
  have htwf : vMyIdTy.WF 1 0 :=
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.lt_succ_self 1⟩
  have hvwf : vMyIdVal.WF 1 0 :=
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.zero_lt_two⟩
  refine .defn rfl respectsStdHooks_myId_w htwf hvwf htyU hvalU rfl (fun _ _ h => h)
    (fun _ _ hne h => absurd h.1 hne) (fun _ _ hne h => absurd h.1 hne)
    (fun _ _ hne h => absurd h.1 hne) ?_ ?_
  · intro us _ hor
    have hu6 : us.getD 0 0 ≤ 6 := hor.elim (fun h => h.2) (fun h => h.2)
    change HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      1 (fun i => us.getD i 0) [] vMyIdVal vMyIdTy
    exact .lamDF (by simp only [InBound8, VLevel.eval]; omega)
      (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
        (by simp only [InBound8, VLevel.eval]; omega))
      (.lamDF (by simp only [InBound8, VLevel.eval]; omega) (.bvar .zero) (.bvar .zero))
  · intro us _ hok
    have hu6 : us.getD 0 0 ≤ 6 := hok.2
    change HasTypeB InBound7 VBudget.empty Spec.VEnv.empty 1 (fun i => us.getD i 0) []
      vMyIdVal vMyIdTy
    exact .lamDF (by simp only [InBound7, VLevel.eval]; omega)
      (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
        (by simp only [InBound7, VLevel.eval]; omega))
      (.lamDF (by simp only [InBound7, VLevel.eval]; omega) (.bvar .zero) (.bvar .zero))

private theorem ul7w_myId_trExprs :
    TrExprS Spec.VEnv.empty {} [lkNmU] .empty lkMyIdTy vMyIdTy ∧
    TrExprS Spec.VEnv.empty {} [lkNmU] .empty lkMyIdVal vMyIdVal :=
  ⟨.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
      (.forallE (.bvar rfl) (.bvar rfl)),
   .lam (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])) (.lam (.bvar rfl) (.bvar rfl))⟩

private theorem ul7w_addDecl_eq_castB7 :
    AddDeclCastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      (.induct vEqDecl) budEq7 budEq7 envEq := by
  have hEqWFB7 : InductWFB InBound7 VBudget.empty Spec.VEnv.empty vEqDecl okLe5 :=
    vEqDecl_inductWFB_gen_w inBoundWf_le7 vEqDecl_wf
      (fun u hu => by have h := hu u List.mem_cons_self; simp [InBound7]; omega)
  exact .induct hEqWFB7 respectsStdHooks_eq_w

private theorem ul7w_addDecl_quot_castB7 :
    AddDeclCastB7 budEq7 budEq7 envEq (fun _ _ _ _ _ _ => False) .quot
      budQuot7 budQuot7 envQuot := by
  have hInQ : ∀ u, (budQuot7.okConst vNameQuot [u] ∨ budQuot7.okConst vNameQuotMk [u] ∨
      budQuot7.okConst vNameQuotInd [u] ∨ budQuot7.okDefEq vQuotIndDefEq [u]) →
      InBound7 u := by
    intro u hor
    have hok : okLe5 [u] := by
      rcases hor with h | h | h | h <;> simpa [budQuot7] using h
    have hu : u ≤ 5 := hok u List.mem_cons_self
    simp [InBound7]; omega
  have hInL : ∀ u w, (budQuot7.okConst vNameQuotLift [u, w] ∨
      budQuot7.okDefEq vQuotLiftDefEq [u, w]) → InBound7 u ∧ InBound7 w := by
    intro u w hor
    have hok : okLe5 [u, w] := by
      rcases hor with h | h
      · have hne1 : vNameQuotLift ≠ vNameQuot :=
          (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift").symm
        have hne2 : vNameQuotLift ≠ vNameQuotMk := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
        have hne3 : vNameQuotLift ≠ vNameQuotInd := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
        simpa [budQuot7, hne1, hne2, hne3] using h
      · simpa [budQuot7] using h
    exact ⟨by have := hok u (by simp); simp [InBound7]; omega,
           by have := hok w (by simp); simp [InBound7]; omega⟩
  have hneQ1 : vNameEq ≠ vNameQuot :=
    vName_ne_of_root_w (ra := "Eq") (rb := "Quot") rfl rfl (by decide)
  have hneQ2 : vNameEq ≠ vNameQuotMk :=
    vName_ne_of_root_w (ra := "Eq") (rb := "Quot") rfl rfl (by decide)
  have hneQ3 : vNameEq ≠ vNameQuotInd :=
    vName_ne_of_root_w (ra := "Eq") (rb := "Quot") rfl rfl (by decide)
  have hneQ4 : vNameEq ≠ vNameQuotLift :=
    vName_ne_of_root_w (ra := "Eq") (rb := "Quot") rfl rfl (by decide)
  exact .quot nv_quot_precond rfl (fun _ _ h => h)
    (fun c us h1 h2 h3 h4 h => by
      simp only [budQuot7, h1, h2, h3, h4, or_self, ↓reduceIte] at h; exact h)
    (fun df us h1 h2 h => by simp only [budQuot7, h1, h2, or_self, ↓reduceIte] at h; exact h)
    (fun df us h1 h2 h => by simp only [budQuot7, h1, h2, or_self, ↓reduceIte] at h; exact h)
    hInQ hInL
    (fun u w h => by
      have hok : okLe5 [u, w] := by simpa [budQuot7] using h
      have hne1 : vNameQuotLift ≠ vNameQuot :=
        (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift").symm
      have hne2 : vNameQuotLift ≠ vNameQuotMk := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
      have hne3 : vNameQuotLift ≠ vNameQuotInd := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
      have hEqOk : budEq7.okConst vNameEq [w] := by
        simp [budEq7, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5, hok w (by simp)]
      exact ⟨by simpa [budQuot7, hneQ1, hneQ2, hneQ3, hneQ4] using hEqOk,
        by simp [budQuot7, okLe5, hok u (by simp)],
        by simp [budQuot7, hne1, hne2, hne3, hok]⟩)
    (fun u h => by
      have hok : okLe5 [u] := by simpa [budQuot7] using h
      exact ⟨by simp [budQuot7, hok], by simp [budQuot7, hok], by simp [budQuot7, hok]⟩)

private theorem ul7w_addDecl_nat_castB7 :
    AddDeclCastB7 budQuot7 budQuot7 envQuot (fun _ _ _ _ _ _ => False)
      (.induct vNatDecl) budNat7 budNat7 envNat :=
  .induct (vNatDecl_inductWFB_gen_w inBoundWf_le7 vNatDecl_wf) respectsStdHooks_nat_w

public section

/-! ## 1. Concrete Finite-`Mem 64` `SfDeclLoopInvCastB7` (`SfMetaIndState7 ∧ GEnvModel`) -/

/-- **Concrete `0`-Hyp Finite-`Mem 64` `SfDeclLoopInvCastB7` Foundation:**
builds a concrete finite memory `m0 : Mem 64` (from `wit_ind_mem_exists`) containing a live
decoded `False : Prop` declaration (`witFalseIndDecl = bs_kissat_decls[0]`), an empty live
`LkEnv`, a 1-element `SfDeclsArrayMem`, and satisfying full `SfDeclLoopInvCastB7
SfGEnvModelExtraInv` (carrying `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧
SfGEnvModelExtraInv`)! -/
theorem wit_castB7_empty_heap_mem :
    ∃ (m0 : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64) (F0 : Mem 64 → Prop),
      LiveDeclIn H0 pDecl witFalseIndDecl ∧
      SfDeclsLiveIn [pDecl] [witFalseIndDecl] H0 ∧
      (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 witEnv {} ⋆
        SfDeclsArrayMem witSt 0 [pDecl] ⋆ F0) m0 ∧
      SfDeclLoopInvCastB7 SfGEnvModelExtraInv witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 := by
  obtain ⟨mInd, stInd, pDecl, pBadObj, Rsl, _, _, _, _, _, hDenDecl, _, _, _, _, hmInd⟩ :=
    wit_ind_mem_exists
  have hmSplit : (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
      (LkDecodeEnvData.empty.mem stInd witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl)) mInd := by fperm hmInd
  obtain ⟨mA, mB, hu, hd, hInvA, hmB⟩ := sep_iff.mp hmSplit
  obtain ⟨Fdec, hCoreA⟩ := lkDecodeInv_to_liveHeapInvCore hInvA
  have hm1 : (LkLiveHeapInvCore witRt stInd.1 ⋆ LkDecodeEnvData.empty.mem stInd witEnv ⋆
      region witSt 216 ⋆
      (Fdec ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       cell (t := i32) witErr 0#32 ⋆ Rsl)) mInd := by
    have h0 : ((LkLiveHeapInvCore witRt stInd.1 ⋆ Fdec) ⋆ _) mInd :=
      sep_iff.mpr ⟨mA, mB, hu, hd, hCoreA, hmB⟩
    fperm h0
  have hm2 : (LkLiveHeapInvCore witRt stInd.1 ⋆ lkEnvLiveMem stInd.1 witEnv {} ⋆
      region witSt 8 ⋆ (region (witSt + 8#64) 208 ⋆
       Fdec ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       cell (t := i32) witErr 0#32 ⋆ Rsl)) mInd := by
    have hE := sep_mono (P := LkDecodeEnvData.empty.mem stInd witEnv)
      (P' := lkEnvLiveMem stInd.1 witEnv {})
      (fun _ h => ul7w_emptyEnvMem_to_live (by decide) h) (by fperm hm1)
    have hS := wit_region_split (a := witSt) (n₁ := 8) (n₂ := 208) (by decide) (by fperm hE)
    fperm hS
  let bsArr : List UInt8 := Int.toBytes 8 pDecl.toInt
  have hbsLen : bsArr.length = 8 := Int.toBytes_length 8 pDecl.toInt
  have hArrP : SfDeclsArrayMem witSt 0 [pDecl] (bsArr.At witSt) := by
    refine ⟨by simp, ?_⟩
    simp only [Nat.zero_mul, BitVec.add_zero, array64, sep_emp]
    exact rfl
  have hArrR : region witSt 8 (bsArr.At witSt) := ⟨bsArr, hbsLen, rfl⟩
  obtain ⟨m0, hm0⟩ := region_replace_w (by fperm hm2) (bsArr.At witSt) hArrP hArrR
  have hLive1 : SfDeclsLiveIn [pDecl] [witFalseIndDecl] stInd.1 := by
    refine ⟨rfl, fun j p d hpj hdj => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hpj hdj
      subst hpj; subst hdj; exact hDenDecl.2
    | succ k => simp at hpj
  have hInv0 : SfDeclLoopInvCastB7 SfGEnvModelExtraInv witRt witEnv VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty stInd.1 m0 :=
    sfDeclLoopInvCastB7_empty sfGEnvModelExtraInv_empty (by fperm hm0)
  exact ⟨m0, stInd.1, pDecl, _, hDenDecl.2, hLive1, by fperm hm0, hInv0⟩

/-! ## 2. Concrete Multi-Decl `SfDeclLoopInvCastB7` & `DeclAddOutcomeCastB7` Prefix Steps -/

/-- **Concrete `empty → myId.{u}` Step (`SfMetaIndState7 ∧ SfGEnvModelExtraInv` + `CastB8` Lift):**
advances `VBudget.empty → budMyIdOnly` with FULL `SfMetaIndState7` AND `SfGEnvModelExtraInv`
(`GEnvModel boundedHierarchy8` for all `U, v`!), `DeclAddOutcomeCastB7`, and shadow `CastB8` lift!
-/
theorem wit_castB7_step_myId_metaGEnv :
    DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.defnDecl lkMyIdDefnValW)
      budMyIdOnly budMyIdOnly lkenvMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) ∧
    SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv budMyIdOnly budMyIdOnly
      (fun _ _ _ _ _ _ => False) lkenvMyIdOnly envMyIdOnly ∧
    (∃ budSub8' bud8' : VBudget,
      budMyIdOnly.LE budSub8' ∧ budMyIdOnly.LE bud8' ∧
      DeclAddOutcomeCastB VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) (.defnDecl lkMyIdDefnValW)
        budSub8' bud8' lkenvMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)) := by
  have hAddLk : ({} : LkEnv).addConst (.defnInfo lkMyIdDefnValW) = some lkenvMyIdOnly := rfl
  have htwf : vMyIdTy.WF 1 0 :=
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.lt_succ_self 1⟩
  have hvwf : vMyIdVal.WF 1 0 :=
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.zero_lt_two⟩
  have hMyIdAddV : Spec.VEnv.AddDecl Spec.VEnv.empty (.defn vNameMyId 1 vMyIdTy vMyIdVal)
      envMyIdOnly :=
    .defn rfl
      (.forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.forallEDF (.bvar .zero) (.bvar (.succ .zero))))
      (.lamDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.lamDF (.bvar .zero) (.bvar .zero))) htwf hvwf
  have hNotNatOp : ∀ nm : String, envMyIdOnly.constants (VName.mkStr2 "Nat" nm) = none := by
    intro nm
    have hne : VName.mkStr2 "Nat" nm ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hne]
  have hLit : StdLitPreludeOk budMyIdOnly envMyIdOnly := by
    have hneN : vNameNat ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    have hneNZ : vNameNatZero ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    have hneNS : vNameNatSucc ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    have hneS : vNameString ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "String") (rb := "myId") rfl rfl (by decide)
    have hneB : vNameBoolTrue ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Bool") (rb := "myId") rfl rfl (by decide)
    exact stdLitPreludeOk_of_absent
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hneN])
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hneNZ])
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hneNS])
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hneS])
      (fun _ h => by
        simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hneB] at h)
  have hS1 := sfMetaIndState7_step_defn (budSub' := budMyIdOnly) (bud' := budMyIdOnly)
    sfMetaIndState7_empty hAddLk rfl ⟨trivial, trivial, trivial⟩
    (by simp [lkMyIdDefnValW, List.Nodup]) ul7w_myId_trExprs.1 ul7w_myId_trExprs.2 rfl
    respectsStdHooks_myId_w htwf hvwf (by simp [vMyIdTy, VExpr.hasConst])
    (by simp [vMyIdVal, VExpr.hasConst]) hMyIdAddV rfl (fun _ _ h => h)
    (fun _ _ hc => absurd rfl hc) (fun _ _ hd => nomatch hd)
    (fun _ _ hne h => absurd h.1 hne) (fun _ _ hne h => absurd h.1 hne)
    (fun _ _ hne h => absurd h.1 hne)
    (fun _ => ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨rfl, h.2⟩⟩)
    (fun us _ hor => by
      have hu6 : us.getD 0 0 ≤ 6 := hor.elim (fun h => h.2) (fun h => h.2)
      change HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        1 (fun i => us.getD i 0) [] vMyIdVal vMyIdTy
      exact .lamDF (by simp only [InBound8, VLevel.eval]; omega)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
          (by simp only [InBound8, VLevel.eval]; omega))
        (.lamDF (by simp only [InBound8, VLevel.eval]; omega) (.bvar .zero) (.bvar .zero)))
    (fun us _ hok => by
      have hu6 : us.getD 0 0 ≤ 6 := hok.2
      change HasTypeB InBound7 VBudget.empty Spec.VEnv.empty 1 (fun i => us.getD i 0) []
        vMyIdVal vMyIdTy
      exact .lamDF (by simp only [InBound7, VLevel.eval]; omega)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
          (by simp only [InBound7, VLevel.eval]; omega))
        (.lamDF (by simp only [InBound7, VLevel.eval]; omega) (.bvar .zero) (.bvar .zero)))
    (natOps_of_no_ops_w (fun _ hs => hNotNatOp _)) hLit
  have hG1 : SfGEnvModelExtraInv budMyIdOnly budMyIdOnly (fun _ _ _ _ _ _ => False)
      lkenvMyIdOnly envMyIdOnly :=
    fun _ _ hvPos => ⟨_, gEnvModel_myIdOnly boundedHierarchy8 hvPos
      ul7w_budMyIdOnly_ok_iff.1 ul7w_budMyIdOnly_ok_iff.2⟩
  have hFresh1 : EnvFreshAligned lkenvMyIdOnly envMyIdOnly := fun nm hf => by
    have hne : nm ≠ lkNmMyId := fun h => by
      subst h; simp [lkenvMyIdOnly, lkMyIdEntry, LkEnv.find?] at hf
    have hneV : lkNameToVName nm ≠ vNameMyId := fun h =>
      hne (lkNameToVName_inj (by
        have hmy : lkNameToVName lkNmMyId = vNameMyId := by
          simp [lkNmMyId, vNameMyId, lkNameToVName, lkStrName1, VName.mkStr1,
            byteArray_toList_eq_data_toList]
        exact h.trans hmy.symm))
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hneV]
  have hLe1 : Spec.VEnv.empty.LE envMyIdOnly :=
    ⟨(fun _ _ hc => nomatch hc), (fun _ hd => nomatch hd)⟩
  have hOut7 : DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.defnDecl lkMyIdDefnValW)
      budMyIdOnly budMyIdOnly lkenvMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) :=
    ⟨hS1.wf7, sfMetaIndState7_to_trEnvCastB7 hS1, hFresh1, hLe1,
     rfl, rfl, by simp [lkMyIdDefnValW, List.Nodup], hAddLk,
     vMyIdTy, vMyIdVal, ul7w_myId_trExprs.1, ul7w_myId_trExprs.2, ul7w_addDecl_myId_castB7⟩
  exact ⟨hOut7, ⟨⟨_, hS1⟩, hG1⟩,
    declAddOutcomeCastB7_to_castB8 (.empty rfl (fun _ _ h => h))
      ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩ hOut7⟩

/-- **Concrete `empty → False` (`bs_kissat` Step 0) `SfMetaIndState7` + `DeclAddOutcomeCastB7` +
Non-Vacuous Consistency + `CastB8` Lift!** -/
theorem wit_castB7_step_false_bs_kissat0 :
    DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) witFalseIndDecl
      budKissat1 budKissat1 lkEnvFalseW envKissat1 (fun _ _ _ _ _ _ => False) ∧
    SfMetaInd7ExtraInv budKissat1 budKissat1 (fun _ _ _ _ _ _ => False) lkEnvFalseW envKissat1 ∧
    envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
    (¬ ∃ t, HasTypeCastB InBound8 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    (∃ budSub8' bud8' : VBudget,
      budKissat1.LE budSub8' ∧ budKissat1.LE bud8' ∧
      DeclAddOutcomeCastB VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) witFalseIndDecl
        budSub8' bud8' lkEnvFalseW envKissat1 (fun _ _ _ _ _ _ => False)) := by
  have hFalseWFB7 : InductWFB InBound7 VBudget.empty Spec.VEnv.empty vFalseDecl (fun _ => True) :=
    vFalseDecl_inductWFB_gen_w inBoundWf_le7 ul7w_falseDecl_wf_empty
  have hAddInd : AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkEnvFalseW
      envKissat1 := ul7w_addInduct_witFalse
  have hDom : AddInductDomainClosed {} lkEnvFalseW [witFalseIndType] := ul7w_dom_witFalse
  have hNoDefEqsF : ∀ df, df ∉ vFalseDecl.allDefEqs := by
    intro df hdf
    have hNil : vFalseDecl.allDefEqs = [] := by
      simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
        VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct,
        VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
        VInductDecl.allCtors, VInductDecl.allCtors.go, vFalseDecl]
    rw [hNil] at hdf; cases hdf
  have hAllInv : InductDefEqAllInv InBound8 budKissat1 envKissat1
      (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vFalseDecl) I np ni nf nrecs curIdx) vFalseDecl :=
    ⟨fun df _ hdf => False.elim (hNoDefEqsF df hdf),
     fun df hdf => False.elim (hNoDefEqsF df hdf)⟩
  obtain ⟨M1, hDM1, _⟩ := dEnvModel_addFalse_dp (H := boundedHierarchy8) (okInd := fun _ => True)
    (InBoundInd := InBound7) envUsesOnlyDeclared_empty
    (dEnvModel_empty boundedHierarchy8 VBudget.empty) ul7w_falseDecl_wf_empty
  have hD1c1 : DOneCtorProjSem boundedHierarchy8 M1
      (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vFalseDecl) I np ni nf nrecs curIdx) :=
    fun h => False.elim (by
      change ocExtend (fun _ _ _ _ _ _ => False) (.induct vFalseDecl) _ _ _ _ _ _ at h
      rw [ul7w_falseDecl_oc_eq] at h; exact h)
  have hRecWf1 : LkEnvRecWfStrong InBound8 budKissat1 envKissat1 lkEnvFalseW := by
    have hSync : IndBudSyncedFor InBound8 budKissat1 envKissat1 vFalseDecl :=
      indBudSyncedFor_addInductBudget (fun _ => inBound7_to_inBound8) envUsesOnlyDeclared_empty
        rfl (fun _ _ h => h) hFalseWFB7
    have hLkF := (addInduct_const_lookup ul7w_falseDecl_wf_empty).1 0 (by decide)
    have hLkFR := (addInduct_const_lookup ul7w_falseDecl_wf_empty).2.2 0 (by decide)
    have hNmF : lkNameToVName lkNmFalseW = vFalseDecl.types[0].name := by
      rw [lkNmFalseW, lkNameToVName_vNameToLkName]
      simp only [vNmFalse, vFalseDecl, vNameFalse, VName.mkStr1, ul7w_falseBytes,
        List.getElem_cons_zero]
    have hNmR : lkNameToVName lkNmFalseRecW = vFalseDecl.types[0].name.mkRec := by
      rw [lkNmFalseRecW, lkNameToVName_vNameToLkName]
      simp only [vNmFalse, vFalseDecl, vNameFalse, VName.mkStr1, ul7w_falseBytes,
        List.getElem_cons_zero]
    have hNmM : lkNameToVName (UnivTcWhnfDeepWpBase.lkRecMajorInductName lkFalseRecValW) =
        vFalseDecl.types[0].name := by
      simpa only [UnivTcWhnfDeepWpBase.lkRecMajorInductName,
        UnivTcWhnfDeepWpBase.lkPeelBindersPure, UnivTcWhnfDeepWpBase.lkAppHeadConstNamePure,
        lkFalseRecValW, lkFalseRecExprW] using hNmF
    have hDeclNe : ∀ nm ∈ vFalseDecl.allDeclaredNames, envKissat1.constants nm ≠ none := by
      intro nm hnm
      simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl
      · change envKissat1.constants vNameFalse = _ at hLkF; rw [hLkF]; simp
      · change envKissat1.constants vNameFalse.mkRec = _ at hLkFR; rw [hLkFR]; simp
    have hRecLookup : ∀ {recNm rv}, lkEnvFalseW.find? recNm = some (.recInfo rv) →
        recNm = lkNmFalseRecW ∧ rv = lkFalseRecValW := by
      intro recNm rv hf; unfold lkEnvFalseW LkEnv.find? at hf; simp only [List.find?_cons] at hf
      split at hf
      · simp at hf
      · split at hf
        · rename_i hnm; simp only [beq_iff_eq] at hnm
          simp only [Option.map_some, Option.some.injEq, LkConstInfo.recInfo.injEq] at hf
          exact ⟨hnm.symm, hf.symm⟩
        · simp at hf
    have hCtorNone : ∀ {cNm cv}, lkEnvFalseW.find? cNm ≠ some (.ctorInfo cv) := by
      intro cNm cv hf; unfold lkEnvFalseW LkEnv.find? at hf; simp only [List.find?_cons] at hf
      split at hf
      · simp at hf
      · split at hf <;> simp at hf
    refine
      { rec_idx_lt := fun hf => by obtain ⟨_, rfl⟩ := hRecLookup hf; decide
      , rec_lparams_len_lt := fun hf => by obtain ⟨_, rfl⟩ := hRecLookup hf; decide
      , rec_rule_rhs_reduced := fun hf hmem => by
          obtain ⟨_, rfl⟩ := hRecLookup hf; simp [lkFalseRecValW] at hmem
      , rec_rule_rhs_noProjNoLet := fun hf hmem => by
          obtain ⟨_, rfl⟩ := hRecLookup hf; simp [lkFalseRecValW] at hmem
      , ctor_nfields_lt := fun hf => False.elim (hCtorNone hf)
      , induct_corr := fun {indNm iv} hf => by
          unfold lkEnvFalseW LkEnv.find? at hf; simp only [List.find?_cons] at hf
          split at hf
          · rename_i hnm; simp only [beq_iff_eq] at hnm; subst hnm
            simp only [Option.map_some, Option.some.injEq, LkConstInfo.inductInfo.injEq] at hf
            subst hf
            refine ⟨vFalseDecl, 0, by decide, rfl, hNmF, rfl, rfl, rfl, rfl,
              (fun h => by simp [lkFalseIndValW] at h),
              ⟨Spec.VEnv.empty, VInductDecl.le_addInduct ul7w_falseDecl_wf_empty,
                ul7w_falseDecl_wf_empty⟩,
              hDeclNe, (fun d hd => Or.inr hd), hLkF, hLkFR, hSync,
              fun ci hci => by simp [vFalseDecl] at hci⟩
          · split at hf <;> simp at hf
      , ctor_in_induct := fun hf => False.elim (hCtorNone hf)
      , rec_corr := fun hf => by
          obtain ⟨rfl, rfl⟩ := hRecLookup hf
          exact ⟨vFalseDecl, 0, by decide, hNmR, hNmM, rfl, rfl, rfl, rfl, rfl,
            ⟨Spec.VEnv.empty, VInductDecl.le_addInduct ul7w_falseDecl_wf_empty,
              ul7w_falseDecl_wf_empty⟩,
            hDeclNe, (fun d hd => Or.inr hd), hLkF, hLkFR, hSync,
            fun _ hr => by simp [lkFalseRecValW] at hr⟩ }
  have hOneCtor1 : OneCtorNonMutNonRec envKissat1 lkEnvFalseW := by
    intro _ _ _ _ _ _ _ hf hct
    unfold lkEnvFalseW LkEnv.find? at hf; simp only [List.find?_cons] at hf
    split at hf
    · simp only [Option.map_some, Option.some.injEq, LkConstInfo.inductInfo.injEq] at hf
      subst hf; simp [lkFalseIndValW] at hct
    · split at hf <;> simp at hf
  have hNotNatOp : ∀ nm : String, envKissat1.constants (VName.mkStr2 "Nat" nm) = none := by
    intro nm
    rw [envKissat1, addInduct_lookup_old (by
      intro hm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;>
        exact vName_ne_of_root_w (ra := "Nat") (rb := "False") rfl rfl (by decide) h)]; rfl
  have hLit1 : StdLitPreludeOk budKissat1 envKissat1 := by
    have hNone : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList → r ≠ "False" →
        envKissat1.constants nm = none := by
      intro nm r hr hne
      rw [envKissat1, addInduct_lookup_old (by
        intro hm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;>
          exact vName_ne_of_root_w (ra := r) (rb := "False") hr rfl hne rfl)]; rfl
    exact stdLitPreludeOk_of_absent
      (hNone vNameNat "Nat" rfl (by decide))
      (hNone vNameNatZero "Nat" rfl (by decide))
      (hNone vNameNatSucc "Nat" rfl (by decide))
      (hNone vNameString "String" rfl (by decide))
      (fun _ h => by rw [hNone vNameBoolTrue "Bool" rfl (by decide)] at h; cases h)
  have hS1raw := sfMetaIndState7_step_induct sfMetaIndState7_empty hAddInd hDom hFalseWFB7
    respectsStdHooks_false_w hAllInv hDM1 hD1c1 hRecWf1 hOneCtor1
    (natOps_of_no_ops_w (fun _ hs => hNotNatOp _)) hLit1
  have hS1 : SfMetaIndState7 budKissat1 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False)
      lkEnvFalseW M1 := ul7w_falseDecl_oc_eq ▸ hS1raw
  have hFresh1 : EnvFreshAligned lkEnvFalseW envKissat1 :=
    envFreshAligned_addInduct envFreshAligned_empty hAddInd
  have hFalseIn : envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h := (addInduct_const_lookup ul7w_falseDecl_wf_empty).1 0 (by decide)
    simpa [envKissat1, vFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls,
      stdFalseName, vNameFalse] using h
  have hOut7 : DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) witFalseIndDecl
      budKissat1 budKissat1 lkEnvFalseW envKissat1 (fun _ _ _ _ _ _ => False) :=
    ⟨hS1.wf7, sfMetaIndState7_to_trEnvCastB7 hS1, hFresh1,
     VInductDecl.le_addInduct ul7w_falseDecl_wf_empty,
     vFalseDecl, ul7w_falseDecl_oc_eq.symm, hAddInd,
     .induct hFalseWFB7 respectsStdHooks_false_w⟩
  exact ⟨hOut7, ⟨M1, hS1⟩, hFalseIn, wfStd3CastB7_consistent hS1.wf7 hFalseIn,
    declAddOutcomeCastB7_to_castB8 (.empty rfl (fun _ _ h => h))
      ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩ hOut7⟩

/-- **Concrete 3-Step `empty → Eq.{u} → Quot → Nat` (`budNat7`!) `DeclAddOutcomeCastB7` Chain +
Shadow `CastB8` Lift:**
advances `VBudget.empty → budEq7 → budQuot7 → budNat7` (`{} → lkenvW1 → lkenvW2 → lkenvW3`,
`Spec.VEnv.empty → envEq → envQuot → envNat`) step-by-step in `CastB7`, lifting all 3 steps into
`CastB8` via `declAddOutcomeCastB7_to_castB8`! -/
theorem wit_castB7_chain_eq_quot_nat7 :
    let dEq : LkDecl := .inductDecl [lkStrName1 "u"] 2
      [{ name := lkStrName1 "Eq", type := lkEqIndValW.toConstantVal.type
       , ctors := [{ name := lkStrName2 "Eq" "refl", type := lkEqReflValW.toConstantVal.type }] }]
      false
    let dNat : LkDecl := .inductDecl [] 0
      [{ name := lkStrName1 "Nat", type := lkNatIndValW.toConstantVal.type
       , ctors := [{ name := lkStrName2 "Nat" "zero", type := lkNatZeroValW.toConstantVal.type }
                 , { name := lkStrName2 "Nat" "succ", type := lkNatSuccValW.toConstantVal.type }] }]
      false
    WFStd3CastB7 budNat7 budNat7 envNat (fun _ _ _ _ _ _ => False) ∧
    TrEnvCastB7 budNat7 budNat7 envNat (fun _ _ _ _ _ _ => False) lkenvW3 ∧
    EnvFreshAligned lkenvW3 envNat ∧
    DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) dEq budEq7 budEq7 lkenvW1 envEq (fun _ _ _ _ _ _ => False) ∧
    DeclAddOutcomeCastB7 budEq7 budEq7 lkenvW1 envEq
      (fun _ _ _ _ _ _ => False) .quotDecl budQuot7 budQuot7 lkenvW2 envQuot
      (fun _ _ _ _ _ _ => False) ∧
    DeclAddOutcomeCastB7 budQuot7 budQuot7 lkenvW2 envQuot
      (fun _ _ _ _ _ _ => False) dNat budNat7 budNat7 lkenvW3 envNat
      (fun _ _ _ _ _ _ => False) ∧
    (∃ budSub8' bud8' : VBudget, budNat7.LE budSub8' ∧ budNat7.LE bud8' ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8' bud8' envNat (fun _ _ _ _ _ _ => False)) := by
  intro dEq dNat
  have hQoc : ocExtend (fun _ _ _ _ _ _ => False) .quot = (fun _ _ _ _ _ _ => False) :=
    ocExtend_eq_of_not_induct (fun _ _ _ _ _ _ => False) .quot (fun _ h => by cases h)
  have hwf1 : WFStd3CastB7 budEq7 budEq7 envEq (fun _ _ _ _ _ _ => False) :=
    ul7w_eqDecl_oc_eq ▸ .decl (.empty rfl (fun _ _ h => h)) ul7w_addDecl_eq_castB7
  have hwf2 : WFStd3CastB7 budQuot7 budQuot7 envQuot (fun _ _ _ _ _ _ => False) :=
    hQoc ▸ .decl hwf1 ul7w_addDecl_quot_castB7
  have hwf3 : WFStd3CastB7 budNat7 budNat7 envNat (fun _ _ _ _ _ _ => False) :=
    ul7w_natDecl_oc_eq ▸ .decl hwf2 ul7w_addDecl_nat_castB7
  have htr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hEqWFB8 : InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty vEqDecl okLe5 :=
    vEqDecl_inductWFB_gen_w inBoundWf_le8 vEqDecl_wf
      (fun u hu => by have h := hu u List.mem_cons_self; omega)
  obtain ⟨_, htr1_8, hle1⟩ := trEnvCastB_addInduct_pres htr0 lkenvW1_addInduct_w.1
    lkenvW1_addInduct_w.2 rfl hEqWFB8 respectsStdHooks_eq_w
  have hFresh1 : EnvFreshAligned lkenvW1 envEq :=
    envFreshAligned_addInduct envFreshAligned_empty lkenvW1_addInduct_w.1
  have htr1 : TrEnvCastB7 budEq7 budEq7 envEq (fun _ _ _ _ _ _ => False) lkenvW1 :=
    ⟨hwf1, htr1_8.consts_tr, htr1_8.quot_tr, htr1_8.defns_tr⟩
  have htr1' : TrEnv' lkenvW1 envEq :=
    (trEnv'_addInduct_pres trEnv'_empty lkenvW1_addInduct_w.1 lkenvW1_addInduct_w.2).1
  have hRefl1 : ∀ iv, lkenvW1.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"] := by
    intro iv hf; unfold lkenvW1 LkEnv.find? at hf
    simp [lkStrName1, lkStrName2] at hf; subst hf; rfl
  have hOkQ : lkEnvAddQuotPure lkenvW1 = .ok lkenvW2 := by
    have hEqFind : lkenvW1.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndValW) := by
      unfold lkenvW1 LkEnv.find?; simp [lkStrName1, lkStrName2]
    have hReflFind : lkenvW1.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflValW) := by
      have hneRR : (lkStrName2 "Eq" "rec" == lkStrName2 "Eq" "refl") = false :=
        lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
      unfold lkenvW1 LkEnv.find?; simp [hneRR]
    have hChk : lkQuotCheckEqTypePure lkenvW1 = true := by
      unfold lkQuotCheckEqTypePure
      rw [hEqFind]; dsimp only
      have hTy1 :
          (lkExpectedEqType (lkStrName1 "u")).eqv lkEqIndValW.toConstantVal.type = true := by
        simp [lkExpectedEqType, lkQuotRelTy, lkEqIndValW, LkExpr.eqv, LkExpr.eqWith]
      rw [show lkEqIndValW.toConstantVal.levelParams = [lkStrName1 "u"] from rfl,
        show lkEqIndValW.ctors = [lkStrName2 "Eq" "refl"] from rfl]
      dsimp only; rw [hTy1, ite_eq_left rfl, hReflFind]
      simp [lkExpectedEqReflType, lkEqReflValW, LkConstInfo.levelParams, LkConstInfo.type,
        LkConstInfo.toConstantVal, LkExpr.eqv, LkExpr.eqWith]
    have hQNone : ∀ q, vNameRoot (lkNameToVName q) = some "Quot".toUTF8.toList →
        lkenvW1.find? q = none := by
      intro q hq
      have hne : ∀ s, vNameRoot (lkNameToVName s) = some "Eq".toUTF8.toList → (s == q) = false :=
        fun s hs => lkName_eq_false_w
          (vName_ne_of_root_w (ra := "Eq") (rb := "Quot") hs hq (by decide))
      unfold lkenvW1 LkEnv.find?
      simp only [List.find?_cons, List.find?_nil, Option.map_none,
        hne (lkStrName2 "Eq" "rec") rfl, hne (lkStrName2 "Eq" "refl") rfl,
        hne (lkStrName1 "Eq") rfl]
    have hDup : (lkenvW1.contains (lkStrName1 "Quot") ||
        lkenvW1.contains (lkStrName2 "Quot" "mk") ||
        lkenvW1.contains (lkStrName2 "Quot" "lift") ||
        lkenvW1.contains (lkStrName2 "Quot" "ind")) = false := by
      simp only [LkEnv.contains, hQNone (lkStrName1 "Quot") rfl,
        hQNone (lkStrName2 "Quot" "mk") rfl, hQNone (lkStrName2 "Quot" "lift") rfl,
        hQNone (lkStrName2 "Quot" "ind") rfl, Option.isSome_none, Bool.or_self]
    unfold lkEnvAddQuotPure
    rw [show lkenvW1.quotInit = false from rfl, hChk, hDup]
    rfl
  obtain ⟨_, _, hAddQ, hTrQ, _, _⟩ := lkEnvAddQuotPure_sound_trEnv htr1' rfl hRefl1
    ⟨nv_quot_precond.2.2.1, nv_quot_precond.2.2.2.1, nv_quot_precond.2.2.2.2.1,
     nv_quot_precond.2.2.2.2.2⟩ hOkQ
  have hFresh2 : EnvFreshAligned lkenvW2 envQuot := envFreshAligned_addQuot hFresh1 hAddQ
  have htr2 : TrEnvCastB7 budQuot7 budQuot7 envQuot (fun _ _ _ _ _ _ => False) lkenvW2 :=
    ⟨hwf2,
     fun nm ci hf => let ⟨vc, hvc, hnd, huv, htr, _⟩ := hTrQ.consts_tr nm ci hf
       ⟨vc, hvc, hnd, huv, htr⟩,
     hTrQ.quot_tr,
     fun nm dv hfd _ => by
       unfold LkEnv.findDefn? at hfd
       split at hfd
       · rename_i heq
         unfold LkEnv.find? lkenvW2 lkenvW1 at heq
         simp only [List.find?_cons] at heq
         repeat (split at heq; · simp at heq)
         simp at heq
       · simp at hfd⟩
  obtain ⟨bs8_2, b8_2, _, _, hwf8_2⟩ := wfStd3CastB7_to_wfStd3CastB8 hwf2
  have htr2_8 : TrEnvCastB (fun k => k ≤ 8) bs8_2 b8_2 envQuot (fun _ _ _ _ _ _ => False) lkenvW2 :=
    htr2.to_trEnvCastB8 hwf8_2
  have hNatWFB8 : InductWFB (fun k => k ≤ 8) bs8_2 envQuot vNatDecl (fun _ => True) :=
    vNatDecl_inductWFB_gen_w inBoundWf_le8 vNatDecl_wf
  obtain ⟨_, htr3_8, hle3⟩ := trEnvCastB_addInduct_pres htr2_8 lkenvW3_addInduct_w.1
    lkenvW3_addInduct_w.2 rfl hNatWFB8 respectsStdHooks_nat_w
  have hFresh3 : EnvFreshAligned lkenvW3 envNat :=
    envFreshAligned_addInduct hFresh2 lkenvW3_addInduct_w.1
  have htr3 : TrEnvCastB7 budNat7 budNat7 envNat (fun _ _ _ _ _ _ => False) lkenvW3 :=
    ⟨hwf3, htr3_8.consts_tr, htr3_8.quot_tr, htr3_8.defns_tr⟩
  have hOut1 : DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) dEq budEq7 budEq7 lkenvW1 envEq (fun _ _ _ _ _ _ => False) :=
    ⟨hwf1, htr1, hFresh1, hle1, vEqDecl, ul7w_eqDecl_oc_eq.symm, lkenvW1_addInduct_w.1,
     ul7w_addDecl_eq_castB7⟩
  have hOut2 : DeclAddOutcomeCastB7 budEq7 budEq7 lkenvW1 envEq
      (fun _ _ _ _ _ _ => False) .quotDecl budQuot7 budQuot7 lkenvW2 envQuot
      (fun _ _ _ _ _ _ => False) :=
    ⟨hwf2, htr2, hFresh2, VEnv.le_addQuot nv_quot_precond,
     Or.inr ⟨rfl, rfl, hAddQ, ul7w_addDecl_quot_castB7⟩⟩
  have hOut3 : DeclAddOutcomeCastB7 budQuot7 budQuot7 lkenvW2 envQuot
      (fun _ _ _ _ _ _ => False) dNat budNat7 budNat7 lkenvW3 envNat
      (fun _ _ _ _ _ _ => False) :=
    ⟨hwf3, htr3, hFresh3, hle3, vNatDecl, ul7w_natDecl_oc_eq.symm, lkenvW3_addInduct_w.1,
     ul7w_addDecl_nat_castB7⟩
  exact ⟨hwf3, htr3, hFresh3, hOut1, hOut2, hOut3, wfStd3CastB7_to_wfStd3CastB8 hwf3⟩

/-! ## 3. Live `sfDeclLoop_prefixGuided_sound` Execution on Concrete `Mem 64` -/

/-- Prefix invariant for `bs_kissat` step 0 (`empty ↦ lkEnvFalseW / envKissat1 / budKissat1`),
carrying `SfMetaIndState7` at every index `idx`. -/
@[expose] def witKissat0PrefixInv :
    Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop
  | 0, budSub, bud, oc, lkenv, env =>
      SfMetaInd7ExtraInv budSub bud oc lkenv env ∧
      budSub = VBudget.empty ∧ bud = VBudget.empty ∧
      oc = (fun _ _ _ _ _ _ => False) ∧ lkenv = {} ∧ env = Spec.VEnv.empty
  | _, budSub, bud, oc, lkenv, env =>
      SfMetaInd7ExtraInv budSub bud oc lkenv env ∧
      budSub = budKissat1 ∧ bud = budKissat1 ∧
      oc = (fun _ _ _ _ _ _ => False) ∧ lkenv = lkEnvFalseW ∧ env = envKissat1

/-- **Live `0`-Hyp `sfDeclLoop_prefixGuided_sound` Execution (`empty → False`, `bs_kissat` 0):**
constructs a positive-`rc = 0#32` `SfLoopStepSoundPrefixGuided` step spec `S_step` advancing
`SfDeclLoopInvExt (witKissat0PrefixInv idx)` across `[witFalseIndDecl]` (`bs_kissat_decls[0]`),
runs `sfDeclLoop_prefixGuided_sound` LIVE on concrete finite memory `m0`, and extracts BOTH
`SfStreamSoundCastB7Ext (witKissat0PrefixInv 1)` AND `SfStreamSoundCastB8`! -/
theorem wit_castB7_live_loop_false_prefixGuided :
    ∃ (m0 : Mem 64) (pDecl : BitVec 64)
      (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SpecMono S_step ∧
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
        (fun (rc, ()) _ =>
          rc = 0#32 →
          SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8) := by
  obtain ⟨m0, H0, pDecl, F0, _, hLiveList, hm0, hInv0⟩ := wit_castB7_empty_heap_mem
  let S_step : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun (_, _, _, p, _, _, ()) m Q _ =>
    Q (13#32, ()) m ∨
    ∃ (H' : LkHeapMap) (m' : Mem 64) (F' : Mem 64 → Prop),
      p = pDecl ∧
      (SfLiveEnvCore (lkConcreteHeapDen witRt) H' witEnv lkEnvFalseW ⋆
       emp ⋆ SfDeclsArrayMem witSt 1 [] ⋆ emp ⋆ F') m' ∧
      Q (0#32, ()) m'
  have hMono : SpecMono S_step := by
    rintro ⟨_, _, _, p, _, _, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    rcases h with h1 | ⟨H', m', F', hp, hm', hq⟩
    · exact Or.inl (hi _ _ h1)
    · exact Or.inr ⟨H', m', F', hp, hm', hi _ _ hq⟩
  have hStep : SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
      (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
      witRt 0#64 0#64 witEnv witSt 0#64 := by
    intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hIdxLt hDrop _ hInv _ _ hLive _ _ hPre
    have hIdx0 : idx = 0 := by simp at hIdxLt; omega
    subst hIdx0
    simp only [List.drop_zero, List.cons.injEq] at hDrop
    obtain ⟨rfl, rfl⟩ := hDrop
    have hpsNil : ps = [] := by
      have hlen := hLive.1; simp at hlen; exact hlen
    subst hpsNil
    obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hInv.2.2.2.2.2.2
    rcases hPre with hFail | ⟨H', m', F', hp, hm', hQ0⟩
    · exact Or.inl ⟨hFail, fun h0 => absurd h0 (by decide)⟩
    · refine Or.inr ⟨H', m', F', hp, hm', hQ0, fun _ => ?_⟩
      obtain ⟨hOutF, hMetaF, _, _, _⟩ := wit_castB7_step_false_bs_kissat0
      have hLiveEnv' : SfLiveEnvMem (lkConcreteHeapDen witRt) H' witEnv lkEnvFalseW m' :=
        sfLiveEnvMem_iff_core.mpr ⟨emp ⋆ SfDeclsArrayMem witSt 1 [] ⋆ emp ⋆ F', by fperm hm'⟩
      have hInv' : SfDeclLoopInvExt (witKissat0PrefixInv 1) witRt witEnv budKissat1 budKissat1
          (fun _ _ _ _ _ _ => False) lkEnvFalseW envKissat1 H' m' :=
        ⟨hOutF.1, hOutF.2.1, hOutF.2.2.1, hOutF.2.2.2.1,
         sfLiveEnvMem_to_heapInv hLiveEnv', hLiveEnv', hMetaF, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨budKissat1, budKissat1, (fun _ _ _ _ _ _ => False), lkEnvFalseW, envKissat1, H', F',
        hInv', trivial, hOutF.2.2.2.1, hOutF, ⟨rfl, fun _ _ _ h => by simp at h⟩, hm'⟩
  have hSup1 : ∀ d ∈ [witFalseIndDecl], SfSupportedDecl d := by
    intro d hd; simp only [List.mem_singleton] at hd; subst hd; trivial
  have hPol1 : SfStreamPolicyOnCastB LkAxiomIsCanonStd3 VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty [witFalseIndDecl] := by
    have hPolK := sfUnivStepStreamPolicyOk_bs_kissat bs_kissat_decls sfDecodeFilePure_bs_kissat.1
    have hEqHead : ∃ rest, bs_kissat_decls = witFalseIndDecl :: rest := by
      refine ⟨bs_kissat_decls.tail, ?_⟩
      simp only [bs_kissat_decls, mkNativeBinDecls, mkNativeBinPreludeDecls, List.cons_append,
        List.tail_cons, witFalseIndDecl, witFalseIndType, witIndName, lkStrName1, ul7w_falseBytes]
    obtain ⟨rest, hBsEq⟩ := hEqHead
    rw [hBsEq] at hPolK
    exact ⟨hPolK.1, fun _ _ _ _ _ _ => trivial⟩
  have hInvP0 : SfDeclLoopInvExt (witKissat0PrefixInv 0) witRt witEnv VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 :=
    ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hInv0.2.2.2.1, hInv0.2.2.2.2.1, hInv0.2.2.2.2.2.1,
     sfMetaInd7ExtraInv_empty, rfl, rfl, rfl, rfl, rfl⟩
  have hMemLoop : (SfLiveEnvCore (lkConcreteHeapDen witRt) H0 witEnv {} ⋆
      emp ⋆ SfDeclsArrayMem witSt 0 [pDecl] ⋆ emp ⋆ F0) m0 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; rw [sep_emp, sep_emp]; fperm hm0
  have hPreLoop : lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
      (fun _ _ => True) := by
    dsimp only [lkSfDeclLoopSpec, lkCps]
    refine ⟨⟨SfDeclsArrayMem witSt 1 [] ⋆ LkLiveHeapInvCore witRt H0 ⋆
        lkEnvLiveMem H0 witEnv {} ⋆ F0, ?_⟩, Or.inl ?_⟩
    · have hSplit : (SfDeclsArrayMem witSt 0 [pDecl] ⋆
          (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 witEnv {} ⋆ F0)) m0 := by fperm hm0
      have hC := sep_mono (P := SfDeclsArrayMem witSt 0 [pDecl])
        (P' := cell64 (witSt + BitVec.ofNat 64 (0 * 8)) pDecl ⋆ SfDeclsArrayMem witSt 1 [])
        (fun _ ha => sfDeclsArrayMem_cons_split ha) hSplit
      fperm hC
    · dsimp only; rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]; trivial
  have hOut := sfDeclLoop_prefixGuided_sound (dsAll := [witFalseIndDecl])
    (PrefixInv := witKissat0PrefixInv) hMono hStep 0 [pDecl] [pDecl] [witFalseIndDecl]
    VBudget.empty VBudget.empty VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
    {} Spec.VEnv.empty H0 F0 m0 (fun _ _ => True) (Nat.zero_le _) rfl rfl hSup1
    ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩
    (.empty rfl (fun _ _ h => h)) hPol1 hInvP0 hLiveList trivial hMemLoop hPreLoop
  refine ⟨m0, pDecl, S_step, hMono, hStep, lkSfDeclLoopSpec_mono hMono hOut ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m' ⟨_, hRes⟩ hrc0
  obtain ⟨_, _, _, _, _, _, _, hInvF, _, _, _, _, hSound8⟩ := hRes hrc0
  exact ⟨sfDeclLoopInvExt_to_streamSoundCastB7Ext hInvF, hSound8⟩

/-! ## 4. Master `0`-Hypothesis Witnesses (`isForall = false`, Compile-Time `#eval`-Verified!) -/

/-- **Wave-E6 Master `0`-Hypothesis Witness 1 (`budNat7` + `myId.{u}` + `sfStreamDefP0`,
`isForall = false`!):** certifies concrete `SfDeclLoopInvCastB7 SfGEnvModelExtraInv` on finite
`Mem 64`, `empty → myId.{u}` (`SfMetaIndState7 ∧ GEnvModel`), 3-step `empty → Eq → Quot → Nat`
(`budNat7`), 5-step `empty → Eq → Quot → Nat → Bool → myId`, and clean projection to
`sfUnivStepNativePostCastB` & `sfUnivNativePostCastB` on `#[sfStreamDefP0]`! -/
theorem nv_loopCastB7_budNat7_myId_zero_hyp :
    -- (A) Concrete finite-`Mem 64` `SfDeclLoopInvCastB7 SfGEnvModelExtraInv` + `CastB8` lift!
    (∃ (m0 : Mem 64) (H0 : LkHeapMap),
      SfDeclLoopInvCastB7 SfGEnvModelExtraInv witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      SfMetaInd7ExtraInv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ∧
      SfGEnvModelExtraInv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ∧
      ∃ budSub8 bud8, SfDeclLoopInvCastB witRt witEnv budSub8 bud8 (fun _ _ _ _ _ _ => False)
        {} Spec.VEnv.empty H0 m0) ∧
    -- (B) Concrete `empty → myId.{u}` step carrying `SfMetaIndState7 ∧ GEnvModel` + `CastB8` lift!
    (SfStreamSoundCastB7Ext (SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv) ∧
     DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
       (fun _ _ _ _ _ _ => False) (.defnDecl lkMyIdDefnValW)
       budMyIdOnly budMyIdOnly lkenvMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) ∧
     SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv budMyIdOnly budMyIdOnly
       (fun _ _ _ _ _ _ => False) lkenvMyIdOnly envMyIdOnly) ∧
    -- (C) Concrete 3-step `empty → Eq.{u} → Quot → Nat` (`budNat7`!) + `PiSpineBoundCastB` +
    --     5-step `empty → Eq → Quot → Nat → Bool → myId` `SfMetaIndState`!
    (WFStd3CastB7 budNat7 budNat7 envNat (fun _ _ _ _ _ _ => False) ∧
     TrEnvCastB7 budNat7 budNat7 envNat (fun _ _ _ _ _ _ => False) lkenvW3 ∧
     EnvFreshAligned lkenvW3 envNat ∧
     (∀ {U v Γ T}, ∃ d : Nat,
       PiSpineBoundCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v d Γ T) ∧
     (∃ M5 : VName → List Nat → boundedHierarchy8.Val,
       SfMetaIndState InBound8 boundedHierarchy8 budW5 budW5 envW5 (fun _ _ _ _ _ _ => False)
         lkenvW5 M5)) ∧
    -- (D) Non-vacuous `sfStreamDefP0` policy + clean projection to `sfUnivStepNativePostCastB`
    --     AND `sfUnivNativePostCastB` via `SfBytesSoundCastB7Ext`!
    (sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 sfStreamDefP0 ∧
     sfUnivStreamPolicyOk LkAxiomIsCanonStd3 sfStreamDefP0 ∧
     SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv) sfStreamDefP0 ∧
     sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[sfStreamDefP0] ⟨0#64, #[]⟩ ∧
     sfUnivNativePostCastB LkAxiomIsCanonStd3 #[sfStreamDefP0] ⟨0#64, #[]⟩) := by
  obtain ⟨m0, H0, _, _, _, _, _, hInv0⟩ := wit_castB7_empty_heap_mem
  obtain ⟨budSub8, bud8, _, _, hCast8⟩ := sfDeclLoopInvCastB7_to_castB8 hInv0
  obtain ⟨hOutMyId, hMetaGMyId, _⟩ := wit_castB7_step_myId_metaGEnv
  obtain ⟨hWfNat7, hTrNat7, hFrNat7, _, _, _, _⟩ := wit_castB7_chain_eq_quot_nat7
  obtain ⟨_, _, hSpineNat7, _, _, _⟩ := wit_crNorm_nat7_bounded8_zero_hyp
  obtain ⟨M5, hS5⟩ := wit_chain_regimeA_eq_quot_nat_bool_myId
  have hStreamMyId : SfStreamSoundCastB7Ext (SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv) :=
    ⟨budMyIdOnly, budMyIdOnly, (fun _ _ _ _ _ _ => False), lkenvMyIdOnly, envMyIdOnly,
     hOutMyId.1, hOutMyId.2.1, hOutMyId.2.2.1, hOutMyId.2.2.2.1, hMetaGMyId,
     fun hF => wfStd3CastB7_consistent hOutMyId.1 hF⟩
  have hBytesDefP0 :
      SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv) sfStreamDefP0 :=
    ⟨[defP0Decl], sfDecodeFilePure_defP0, hStreamMyId⟩
  have hStepPost : sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[sfStreamDefP0] ⟨0#64, #[]⟩ :=
    sfBytesSoundCastB7Ext_to_sfUnivStepNativePostCastB fun bs hget _ _ => by
      simp only [Array.getElem?_eq_getElem (by decide : 0 < (#[sfStreamDefP0] : NativeInputs).size),
        Option.some.injEq] at hget
      subst hget; exact hBytesDefP0
  exact ⟨⟨m0, H0, hInv0, sfDeclLoopInvCastB7_to_metaIndState7 hInv0,
      sfDeclLoopInvCastB7_to_gEnvInv hInv0, budSub8, bud8, hCast8⟩,
    ⟨hStreamMyId, hOutMyId, hMetaGMyId⟩,
    ⟨hWfNat7, hTrNat7, hFrNat7, fun {_ _ _ _} => hSpineNat7, ⟨M5, hS5⟩⟩,
    ⟨sfUnivStepStreamPolicyOk_sfStreamDefP0, sfUnivStreamPolicyOk_sfStreamDefP0,
     hBytesDefP0, hStepPost, sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost⟩⟩

/-- **Wave-E6 Master `0`-Hypothesis Witness 2 (`bs_kissat` Prefix + Live `sfDeclLoop` +
`sfUnivStepNativePostCastB`, `isForall = false`!):** certifies `bs_kissat` decode + policy, live
`sfDeclLoop_prefixGuided_sound` execution on finite `Mem 64` (`empty → False`), full 6-decl
`bs_kissat` prefix (`ocKissat6 ≠ False`), and non-vacuous projection to
`sfUnivStepNativePostCastB` & `sfUnivNativePostCastB` on `#[bs_kissat, mv_kissat]`! -/
theorem nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp :
    -- (A) Exact `bs_kissat` decode & non-vacuous step-indexed policy!
    (sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
     bs_kissat_decls[0]? = some witFalseIndDecl ∧
     sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat) ∧
    -- (B) Live `sfDeclLoop_prefixGuided_sound` execution on concrete `m0` (`empty → False`)
    --     with NON-VACUOUS `False` consistency!
    (∃ (m0 : Mem 64) (pDecl : BitVec 64)
      (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
        (fun (rc, ()) _ =>
          rc = 0#32 →
          SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8)) ∧
    -- (C) Full 6-decl `bs_kissat` prefix (`ocKissat6 ≠ False`, `WFStd3CastB7` → `WFStd3CastB8`,
    --     `DEnvModel`, `DOneCtorProjSem`, `wfStd3CastB7_consistent`)!
    (WFStd3CastB7 budKissat6 budKissat6 envKissat6 ocKissat6 ∧
     ocKissat6 vNameString 0 0 1 0 0 ∧
     ocKissat6 (VName.mkStr1 "ByteArray") 0 0 1 0 0 ∧
     (∃ M6 : VName → List Nat → boundedHierarchy8.Val,
       DEnvModel boundedHierarchy8 budKissat6 envKissat6 M6 ∧
       DOneCtorProjSem boundedHierarchy8 M6 ocKissat6) ∧
     (∃ budSub8 bud8 : VBudget, budKissat6.LE budSub8 ∧ budKissat6.LE bud8 ∧
       WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissat6 ocKissat6) ∧
     ¬ ∃ t, HasTypeCastB InBound8 budKissat6 envKissat6 ocKissat6 0 (fun _ => 0) [] t
       (.const stdFalseName [])) ∧
    -- (D) Non-vacuous `SfBytesSoundCastB7Ext` + projection to `sfUnivStepNativePostCastB` AND
    --     `sfUnivNativePostCastB` on `#[bs_kissat, mv_kissat]`!
    (SfBytesSoundCastB7Ext (witKissat0PrefixInv 1) bs_kissat ∧
     envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
     sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩ ∧
     sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩) := by
  obtain ⟨m0, pDecl, S_step, _, hStep, hLoop⟩ := wit_castB7_live_loop_false_prefixGuided
  obtain ⟨hOutF, hMetaF, hFalseIn, hConsF, _⟩ := wit_castB7_step_false_bs_kissat0
  obtain ⟨_, _, _, _, _, _, ⟨hWF6, hOcStr, hOcBA, ⟨M6, hDM6, h1c6, _⟩, hCons6⟩, _⟩ :=
    nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp.{0}
  have hHead : bs_kissat_decls[0]? = some witFalseIndDecl := by
    simp only [bs_kissat_decls, mkNativeBinDecls, mkNativeBinPreludeDecls, List.cons_append,
      List.getElem?_cons_zero, witFalseIndDecl, witFalseIndType, witIndName, lkStrName1,
      ul7w_falseBytes]
  have hStreamK0 : SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) :=
    ⟨budKissat1, budKissat1, (fun _ _ _ _ _ _ => False), lkEnvFalseW, envKissat1,
     hOutF.1, hOutF.2.1, hOutF.2.2.1, hOutF.2.2.2.1,
     ⟨hMetaF, rfl, rfl, rfl, rfl, rfl⟩,
     fun hF => wfStd3CastB7_consistent hOutF.1 hF⟩
  have hBytesKissat : SfBytesSoundCastB7Ext (witKissat0PrefixInv 1) bs_kissat :=
    ⟨bs_kissat_decls, sfDecodeFilePure_bs_kissat.1, hStreamK0⟩
  have hStepPost :
      sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩ :=
    sfBytesSoundCastB7Ext_to_sfUnivStepNativePostCastB fun bs hget _ _ => by
      simp only [Array.getElem?_eq_getElem
        (by decide : 0 < (#[bs_kissat, mv_kissat] : NativeInputs).size),
        Option.some.injEq] at hget
      subst hget; exact hBytesKissat
  exact ⟨⟨sfDecodeFilePure_bs_kissat.1, hHead, sfUnivStepStreamPolicyOk_bs_kissat⟩,
    ⟨m0, pDecl, S_step, hStep, hLoop⟩,
    ⟨hWF6, hOcStr, hOcBA, ⟨M6, hDM6, h1c6⟩, wfStd3CastB7_to_wfStd3CastB8 hWF6, hCons6⟩,
    ⟨hBytesKissat, hFalseIn, hStepPost,
     sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost⟩⟩

end

/-! ## 5. Compile-Time `isForall = false` (0-Hypothesis!) Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_castB7_empty_heap_mem,
             ``wit_castB7_step_myId_metaGEnv,
             ``wit_castB7_step_false_bs_kissat0,
             ``wit_castB7_chain_eq_quot_nat7,
             ``wit_castB7_live_loop_false_prefixGuided,
             ``nv_loopCastB7_budNat7_myId_zero_hyp,
             ``nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 wit_castB7_empty_heap_mem
#assert_std3 wit_castB7_step_myId_metaGEnv
#assert_std3 wit_castB7_step_false_bs_kissat0
#assert_std3 wit_castB7_chain_eq_quot_nat7
#assert_std3 witKissat0PrefixInv
#assert_std3 wit_castB7_live_loop_false_prefixGuided
#assert_std3 nv_loopCastB7_budNat7_myId_zero_hyp
#assert_std3 nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
