/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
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
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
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

/-! ### Concrete Post-Step `lkEnvFalseW` (`False` + `False.rec`) Finite-`Mem 64` Builder -/

private theorem ul7w_at_append_sep {a b : BitVec 64} {bs1 bs2 : List UInt8} {n1 n2 : Nat}
    {P1 P2 : Mem 64 → Prop} (hl1 : bs1.length = n1) (hl2 : bs2.length = n2)
    (hfit : n1 + n2 ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 n1 = b)
    (h1 : P1 (bs1.At a)) (h2 : P2 (bs2.At b)) : (P1 ⋆ P2) ((bs1 ++ bs2).At a) := by
  have hs := Mem.At_append_sep bs1 bs2 a (by omega)
  rw [hl1, hb] at hs
  have h0 : (Eq (bs1.At a) ⋆ Eq (bs2.At b)) ((bs1 ++ bs2).At a) := hs ▸ rfl
  exact sep_mono (fun _ h => h ▸ h1) (sep_mono_r (fun _ h => h ▸ h2) h0)

private theorem ul7w_mheap_run {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem ul7w_mem_c0Mheap {f : Fn} (hf : f ∈ c0_mheap_fns) :
    f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem ul7w_region_to_mheapSlot (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
    mheapSlot mh m := by
  rw [show (1552 : Nat) = 8 + (8 + (512 + (512 + 512))) from rfl] at hm
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)] at hm
  have e1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e3] at hm
  obtain ⟨m1, m2345, hu1, hd1, h1, h2345⟩ := sep_iff.mp hm
  obtain ⟨m2, m345, hu2, hd2, h2, h345⟩ := sep_iff.mp h2345
  obtain ⟨m3, m45, hu3, hd3, h3, h45⟩ := sep_iff.mp h345
  obtain ⟨m4, m5, hu4, hd4, h4, h5⟩ := sep_iff.mp h45
  obtain ⟨w1, hml1, hm1⟩ := region_to_array64 1 (by decide) h1
  obtain ⟨w2, hml2, hm2⟩ := region_to_array64 1 (by decide) h2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) h3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) h4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) h5
  rcases w1 with _ | ⟨nr, _ | _⟩ <;> try cases hml1
  rcases w2 with _ | ⟨act, _ | _⟩ <;> try cases hml2
  rw [array64_cons, array64_nil, sep_emp] at hm1 hm2
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hm1,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hm2,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem ul7w_add_and_alloc128 (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hBnd : ∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat)
    (hm : (MultiHeapInv witRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv witRt regs' (live.insert p 128) ⋆ region p 128 ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  have hac128 : allocCap (128#64 : BitVec 64).toNat = 128 := by decide
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := ul7w_mheap_run (fn := c0_mheap_add_region)
    (ul7w_mem_c0Mheap (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (witRt, base, 33500#64, ()) m
      (fun (_, ()) m1 => (MultiHeapInv witRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; fperm hm, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
          · rw [hcap33500] at hnd; exact hnd (Or.inr (hBnd r hr))
        · rw [hcap33500] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnone, regs', hgeom, hm2⟩ :=
    ul7w_mheap_run (fn := c0_mheap_malloc) (ul7w_mem_c0Mheap (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (witRt, 128#64, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv witRt regs' (live.insert p 128) ⋆ region p 128 ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by decide) (hoom rNew hrM)
          · subst hcapAc; rw [hac128] at hm2; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
  have hpNs : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  have hlen' : regs'.length = regs.length + 1 := by have := hgeom.1; simp at this; omega
  have hBnd' : ∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi; have hmem0 := List.getElem_mem hi0
    rw [hgi.2.1, hgi.2.2]
    rcases List.mem_append.mp hmem0 with hL | hR
    · exact Nat.le_trans (hBnd _ hL) (Nat.le_add_right _ _)
    · rw [List.mem_singleton] at hR; rw [hR]; exact Nat.le_refl _
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hBnd', hlen', hm2⟩

private theorem ul7w_ctor_atPtr (p : BitVec 64) (tag : Nat) (objs : List (BitVec 64))
    (sc : List UInt8) (hfit : 8 + objs.length * 8 + sc.length ≤ 128) :
    let o : LkHeapObj := { hdr := lkMkCtorHdr tag objs.length sc.length
                         , pay := .ctor objs sc, cap := 128 }
    ∃ mO : Mem 64, o.atPtr p mO ∧ region p 128 mO := by
  intro o
  let endOff : Nat := 8 + objs.length * 8 + sc.length
  let ws : List (BitVec 64) := o.hdr.toWord :: objs
  let bs : List UInt8 := bytes64 ws ++ sc ++ List.replicate (128 - endOff) 0
  have hwsLen : (bytes64 ws).length = 8 + objs.length * 8 := by
    simp [ws, bytes64_length]; omega
  have hpadLen : (List.replicate (128 - endOff) (0 : UInt8)).length = 128 - endOff :=
    List.length_replicate
  have hbsLen : bs.length = 128 := by simp [bs, hwsLen, hpadLen, endOff]; omega
  refine ⟨bs.At p, ?_, ⟨bs, hbsLen, rfl⟩⟩
  have hArr : (cell64 p o.hdr.toWord ⋆ array64 (p + 8#64) objs) ((bytes64 ws).At p) := by
    have h := array64_bytes p ws (by simp [ws]; omega)
    rw [array64_cons] at h; exact h
  have hSc : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc
      (sc.At (p + BitVec.ofNat 64 (8 + objs.length * 8))) := rfl
  have hPad : region (p + BitVec.ofNat 64 endOff) (128 - endOff)
      ((List.replicate (128 - endOff) 0).At (p + BitVec.ofNat 64 endOff)) :=
    ⟨List.replicate (128 - endOff) 0, hpadLen, rfl⟩
  have hOff : p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 sc.length =
      p + BitVec.ofNat 64 endOff := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, endOff]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 := ul7w_at_append_sep (n1 := sc.length) (n2 := 128 - endOff)
    rfl hpadLen (by omega) hOff hSc hPad
  have h1 := ul7w_at_append_sep (n1 := 8 + objs.length * 8) (n2 := sc.length + (128 - endOff))
    hwsLen (by simp [hpadLen]) (by omega) rfl hArr h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr
  dsimp only [o, bs, endOff] at h1 ⊢
  change (cell64 p _ ⋆ _) _
  rw [List.append_assoc]; fperm h1

private theorem ul7w_str_atPtr (p : BitVec 64) (bs0 : List UInt8) (hlen : bs0.length ≤ 32) :
    let o : LkHeapObj :=
      { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := BitVec.ofNat 8 lkTagString }
        pay := .string (bs0.length + 1) (bs0.length + 1) bs0.length (bs0 ++ [0]), cap := 128 }
    ∃ mO : Mem 64, o.atPtr p mO ∧ region p 128 mO := by
  intro o
  let data : List UInt8 := bs0 ++ [0]
  have hdLen : data.length = bs0.length + 1 := by simp [data]
  let ws : List (BitVec 64) :=
    [o.hdr.toWord, BitVec.ofNat 64 (bs0.length + 1), BitVec.ofNat 64 (bs0.length + 1),
     BitVec.ofNat 64 bs0.length]
  let bs : List UInt8 := bytes64 ws ++ data ++ List.replicate (128 - (32 + data.length)) 0
  have hwsLen : (bytes64 ws).length = 32 := by simp [ws, bytes64_length]
  have hpadLen : (List.replicate (128 - (32 + data.length)) (0 : UInt8)).length =
      128 - (32 + data.length) := List.length_replicate
  have hbsLen : bs.length = 128 := by simp [bs, hwsLen, hdLen]; omega
  refine ⟨bs.At p, ?_, ⟨bs, hbsLen, rfl⟩⟩
  have hArr : (cell64 p o.hdr.toWord ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 (bs0.length + 1)) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (bs0.length + 1)) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 bs0.length)) ((bytes64 ws).At p) := by
    have h := array64_bytes p ws (by simp [ws])
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
    have e1 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have e2 : p + 16#64 + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    change (cell64 p _ ⋆ (cell64 (p + 8#64) _ ⋆ (cell64 (p + 8#64 + 8#64) _ ⋆
      cell64 (p + 8#64 + 8#64 + 8#64) _))) _ at h
    rw [e1, e2] at h; fperm h
  have hData : bytes (p + 32#64) data (data.At (p + 32#64)) := rfl
  have hPad : region (p + BitVec.ofNat 64 (32 + data.length)) (128 - (32 + data.length))
      ((List.replicate (128 - (32 + data.length)) 0).At
        (p + BitVec.ofNat 64 (32 + data.length))) :=
    ⟨List.replicate (128 - (32 + data.length)) 0, hpadLen, rfl⟩
  have hOff : p + 32#64 + BitVec.ofNat 64 data.length = p + BitVec.ofNat 64 (32 + data.length) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 := ul7w_at_append_sep (n1 := data.length) (n2 := 128 - (32 + data.length))
    rfl hpadLen (by omega) hOff hData hPad
  have h1 := ul7w_at_append_sep (n1 := 32) (n2 := data.length + (128 - (32 + data.length)))
    hwsLen (by simp [hpadLen]) (by omega) rfl hArr h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr
  dsimp only [o, bs, data] at h1 ⊢
  change (cell64 p _ ⋆ _) _
  rw [List.append_assoc]; fperm h1

private def Ul7BuildInv (k : Nat) (regs : List RegionEntry) (live : AllocMap)
    (H : LkHeapMap) (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  k ≤ 32 ∧ regs.length = k ∧
  (∀ r ∈ regs, r.base.toNat + r.cap ≤ 0x20000 + k * 0x10000) ∧
  addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
  (∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
    o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
    LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
  ∃ F_slack : Mem 64 → Prop,
    (MultiHeapInv witRt regs live ⋆ lkHeapObjsMem H addrs ⋆
     region (BitVec.ofNat 64 (0x20000 + k * 0x10000)) ((32 - k) * 0x10000) ⋆
     F_slack ⋆ F) m

private theorem ul7w_build_push_obj {k : Nat} {regs : List RegionEntry} {live : AllocMap}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k < 32) (hB : Ul7BuildInv k regs live H addrs F m)
    (o : LkHeapObj) (hcap : o.cap = 128) (hrc : o.hdr.rc ≠ 0#32)
    (hwf : o.pay.Wf o.hdr 128) (hcs : LkObjCsSzWf o) (hmpz : o.pay.mpzBuf? = none)
    (hAt : ∀ p, ∃ mO, o.atPtr p mO ∧ region p 128 mO) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (live' : AllocMap)
      (H' : LkHeapMap) (addrs' : List (BitVec 64)) (m' : Mem 64),
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H' p = some o ∧ (H ⊆_heap H') ∧
      Ul7BuildInv (k + 1) regs' live' H' addrs' F m' := by
  rcases hB with ⟨_, hrl, hrb, hnd, hdom, hobj, F_slack, hm⟩
  let base : BitVec 64 := BitVec.ofNat 64 (0x20000 + k * 0x10000)
  have hbaseNat : base.toNat = 0x20000 + k * 0x10000 := by
    simp only [base, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbaseNe0 : base ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [hbaseNat] at this; simp at this
  have hpad0 : initPad base = 0 := by
    unfold initPad; rw [ite_eq_right hbaseNe0, hbaseNat]; omega
  have hremEq : (32 - k) * 0x10000 = 33500 + (32036 + (32 - (k + 1)) * 0x10000) := by omega
  have hNextAddr : base + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 =
      BitVec.ofNat 64 (0x20000 + (k + 1) * 0x10000) := by
    rw [BitVec.add_assoc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hbaseNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hmSplit : (MultiHeapInv witRt regs live ⋆ region base 33500 ⋆
      (lkHeapObjsMem H addrs ⋆
       region (BitVec.ofNat 64 (0x20000 + (k + 1) * 0x10000)) ((32 - (k + 1)) * 0x10000) ⋆
       (region (base + BitVec.ofNat 64 33500) 32036 ⋆ F_slack) ⋆ F)) m := by
    have h0 : (region base ((32 - k) * 0x10000) ⋆
        (MultiHeapInv witRt regs live ⋆ lkHeapObjsMem H addrs ⋆ F_slack ⋆ F)) m := by fperm hm
    rw [hremEq] at h0
    have h1 := wit_region_split (n₁ := 33500) (n₂ := 32036 + (32 - (k + 1)) * 0x10000)
      (by omega) h0
    have h2 := wit_region_split (n₁ := 32036) (n₂ := (32 - (k + 1)) * 0x10000)
      (by omega) (by fperm h1)
    rw [hNextAddr] at h2; fperm h2
  obtain ⟨p, regs', m1, hp0, hpal, hpNs, hnone, hBnd', hrl', hm1⟩ :=
    ul7w_add_and_alloc128 regs (base := base)
      (by unfold mheapMaxRegions; omega) (by omega) hpad0
      (fun r hr => by rw [hbaseNat]; exact hrb r hr) hmSplit
  obtain ⟨mO, hAtO, hRegO⟩ := hAt p
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mO hAtO hRegO
  have hHnone : H p = none := by
    cases hp : H p with
    | none => rfl
    | some o0 =>
      have hl := (hobj p o0 hp).2.2.2.2.1; rw [hnone] at hl; cases hl
  have hpNotMem : p ∉ addrs := fun hmem => by
    obtain ⟨o0, ho0⟩ := (hdom p).mpr hmem; rw [hHnone] at ho0; cases ho0
  let H' : LkHeapMap := fun q => if q = p then some o else H q
  have hSub : H ⊆_heap H' := by
    intro q o0 _ hq
    have hne : q ≠ p := fun heq => by subst heq; rw [hHnone] at hq; cases hq
    exact ⟨o0, by simp [H', hne, hq], rfl, rfl, rfl, rfl⟩
  have hObjsEq : ∀ (xs : List (BitVec 64)), p ∉ xs → lkHeapObjsMem H' xs = lkHeapObjsMem H xs := by
    intro xs hni; induction xs with
    | nil => rfl
    | cons x tl ih =>
      have hne : x ≠ p := fun h => hni (h ▸ List.mem_cons_self)
      have hni' : p ∉ tl := fun h => hni (List.mem_cons_of_mem _ h)
      simp only [lkHeapObjsMem, H', ite_eq_right hne, ih hni']
  have hmObjs : (MultiHeapInv witRt regs' (live.insert p 128) ⋆
      lkHeapObjsMem H' (p :: addrs) ⋆
      region (BitVec.ofNat 64 (0x20000 + (k + 1) * 0x10000)) ((32 - (k + 1)) * 0x10000) ⋆
      (region (base + BitVec.ofNat 64 33500) 32036 ⋆ F_slack) ⋆ F) m2 := by
    dsimp only [lkHeapObjsMem]
    have hHp : H' p = some o := by simp [H']
    rw [hHp, hObjsEq addrs hpNotMem]; fperm hm2
  refine ⟨p, regs', live.insert p 128, H', p :: addrs, m2, hp0, hpNs, by simp [H'], hSub,
    by omega, by omega,
    fun r hr => Nat.le_trans (hBnd' r hr) (by rw [hbaseNat]; omega),
    List.nodup_cons.mpr ⟨hpNotMem, hnd⟩,
    fun q => by
      by_cases hqp : q = p
      · subst hqp; simp [H']
      · simp [H', hqp, hdom q],
    fun q o0 hq => by
      dsimp only [H'] at hq; by_cases hqp : q = p
      · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
        exact ⟨hp0, hpNs, hpal, hrc, by simp [AllocMap.insert, hcap], hcap ▸ hwf, hcs,
          fun _ _ h => by rw [hmpz] at h; cases h⟩
      · simp only [ite_eq_right hqp] at hq
        have ho := hobj q o0 hq
        refine ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ?_, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.1,
          fun mpD lcap hmp => ?_⟩
        · simp [AllocMap.insert, hqp, ho.2.2.2.2.1]
        · have hm0 := ho.2.2.2.2.2.2.2 mpD lcap hmp
          have hmpNe : mpD ≠ p := fun h => by
            subst h; rw [hnone] at hm0; cases hm0.2.2
          exact ⟨hm0.1, hm0.2.1, by simp [AllocMap.insert, hmpNe, hm0.2.2]⟩,
    _, hmObjs⟩

private theorem ul7w_push_ctor {k : Nat} {regs : List RegionEntry} {live : AllocMap}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k < 32) (hB : Ul7BuildInv k regs live H addrs F m)
    (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8)
    (htag : tag ≤ lkMaxCtorTag) (hobjs : objs.length ≤ lkMaxCtorNumObjs)
    (hfit : 8 + objs.length * 8 + sc.length ≤ 128) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (live' : AllocMap)
      (H' : LkHeapMap) (addrs' : List (BitVec 64)) (m' : Mem 64),
      LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc ∧ (H ⊆_heap H') ∧
      Ul7BuildInv (k + 1) regs' live' H' addrs' F m' := by
  let o : LkHeapObj := { hdr := lkMkCtorHdr tag objs.length sc.length
                       , pay := .ctor objs sc, cap := 128 }
  have hAl : lkCtorAlignedSize objs.length sc.length ≤ 128 := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have hcs : LkObjCsSzWf o := lkObjCsSzWf_mkCtor (by omega) hAl
  have hwf : o.pay.Wf o.hdr 128 := by
    refine ⟨?_, ?_, hobjs, hfit, by decide⟩
    · simp only [o, lkMkCtorHdr, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)]; exact htag
    · simp only [o, lkMkCtorHdr, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hobjs; omega)
  obtain ⟨p, regs', live', H', addrs', m', hp0, hpNs, hHp, hSub, hB'⟩ :=
    ul7w_build_push_obj hk hB o rfl (by simp [o, lkMkCtorHdr]) hwf hcs rfl
      (fun q => ul7w_ctor_atPtr q tag objs sc hfit)
  have htagEq : o.hdr.tag.toNat = tag := by
    simp only [o, lkMkCtorHdr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)
  have hothEq : o.hdr.other.toNat = objs.length := by
    simp only [o, lkMkCtorHdr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hobjs; omega)
  have hCtor : LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc :=
    ⟨hp0, hpNs, Or.inl ⟨o, hHp, htagEq, hothEq, rfl⟩⟩
  exact ⟨p, regs', live', H', addrs', m', hCtor, hSub, hB'⟩

private theorem ul7w_push_str {k : Nat} {regs : List RegionEntry} {live : AllocMap}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k < 32) (hB : Ul7BuildInv k regs live H addrs F m)
    (bs0 : List UInt8) (hlen : bs0.length ≤ 32) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (live' : AllocMap)
      (H' : LkHeapMap) (addrs' : List (BitVec 64)) (m' : Mem 64),
      LiveStrIn H' p bs0 ∧ (H ⊆_heap H') ∧
      Ul7BuildInv (k + 1) regs' live' H' addrs' F m' := by
  let o : LkHeapObj :=
    { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := BitVec.ofNat 8 lkTagString }
      pay := .string (bs0.length + 1) (bs0.length + 1) bs0.length (bs0 ++ [0]), cap := 128 }
  have hwf : o.pay.Wf o.hdr 128 :=
    ⟨by simp [o, lkTagString], Nat.succ_pos _, Nat.le_refl _, by simp, by omega, by decide⟩
  have hcs : LkObjCsSzWf o := fun _ _ h => by cases h
  obtain ⟨p, regs', live', H', addrs', m', hp0, hpNs, hHp, hSub, hB'⟩ :=
    ul7w_build_push_obj hk hB o rfl (by simp [o]) hwf hcs rfl
      (fun q => ul7w_str_atPtr q bs0 hlen)
  have hStr : LiveStrIn H' p bs0 :=
    ⟨hp0, hpNs, by omega, Or.inl ⟨o, bs0.length + 1, bs0.length + 1, bs0.length,
      hHp, by simp [o, lkTagString], rfl, rfl⟩⟩
  exact ⟨p, regs', live', H', addrs', m', hStr, hSub, hB'⟩

private theorem ul7w_build_init :
    ∃ (mInit : Mem 64) (Rsl : Mem 64 → Prop),
      Ul7BuildInv 0 [] AllocMap.empty LkHeapMap.empty []
        (lkRtMetaMem witRt
          { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
          , liveMpzLimbs := 0, oomDrops := 0 } ⋆
         region witEnv 64 ⋆ region 0x11000#64 64 ⋆ Rsl) mInit := by
  let slab0 : Mem 64 := (List.replicate 0x220000 0).At 0#64
  have h0 : region 0#64 0x220000 slab0 := ⟨List.replicate 0x220000 0, List.length_replicate, rfl⟩
  rw [show (0x220000 : Nat) =
      0x10000 + (1552 + (48 + (448 + (64 + (1984 + (64 + (61376 + 0x200000))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = witRt := by decide
  have a2 : witRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 48 + BitVec.ofNat 64 448 = witEnv := by
    decide
  have a3 : witEnv + BitVec.ofNat 64 64 + BitVec.ofNat 64 1984 = 0x11000#64 := by decide
  have a4 : 0x11000#64 + BitVec.ofNat 64 64 + BitVec.ofNat 64 61376 = 0x20000#64 := by decide
  rw [a1, a2, a3, a4] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (witRt + 1552#64 + 48#64) 448 ⋆
    region (witEnv + 64#64) 1984 ⋆ region (0x11000#64 + 64#64) 61376
  have hInit : (mheapSlot witRt ⋆
      (region (witRt + 1552#64) 48 ⋆ region witEnv 64 ⋆ region 0x11000#64 64 ⋆
       region 0x20000#64 0x200000 ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => ul7w_region_to_mheapSlot witRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := ul7w_mheap_run (fn := c0_mheap_init)
    (ul7w_mem_c0Mheap (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (witRt, ()) slab0
      (fun () m1 => (MultiHeapInv witRt [] AllocMap.empty ⋆
        (region (witRt + 1552#64) 48 ⋆ region witEnv 64 ⋆ region 0x11000#64 64 ⋆
         region 0x20000#64 0x200000 ⋆ Rsl)) m1) _
      ⟨_, hInit, fun _ h => h⟩)
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
  have hMeta : lkRtMetaMem witRt rm0 ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).At
      (witRt + 1552#64)) := by
    have h := array64_bytes (witRt + 1552#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide)
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
      array64_nil, sep_emp] at h
    unfold lkRtMetaMem; dsimp only [rm0]
    have e1 : witRt + 1552#64 + 8#64 = witRt + 1560#64 := by decide
    have e2 : witRt + 1560#64 + 8#64 = witRt + 1568#64 := by decide
    have e3 : witRt + 1568#64 + 8#64 = witRt + 1576#64 := by decide
    have e4 : witRt + 1576#64 + 8#64 = witRt + 1584#64 := by decide
    have e5 : witRt + 1584#64 + 8#64 = witRt + 1592#64 := by decide
    change (cell64 (witRt + 1552#64) 0#64 ⋆ (cell64 (witRt + 1552#64 + 8#64) 0#64 ⋆
      (cell64 (witRt + 1552#64 + 8#64 + 8#64) 0#64 ⋆
      (cell64 (witRt + 1552#64 + 8#64 + 8#64 + 8#64) 0#64 ⋆
      (cell64 (witRt + 1552#64 + 8#64 + 8#64 + 8#64 + 8#64) 0#64 ⋆
       cell64 (witRt + 1552#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 0#64))))) _ at h
    rw [e1, e2, e3, e4, e5] at h; fperm h
  have hMetaR : region (witRt + 1552#64) 48
      ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).At (witRt + 1552#64)) :=
    ⟨bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64], by simp [bytes64_length], rfl⟩
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) _ hMeta hMetaR
  refine ⟨m2, Rsl, by decide, rfl, (fun _ h => by cases h), List.nodup_nil,
    (fun _ => by simp [LkHeapMap.empty]), (fun _ _ h => by cases h), emp, ?_⟩
  dsimp only [lkHeapObjsMem]
  rw [show BitVec.ofNat 64 (0x20000 + 0 * 0x10000) = 0x20000#64 from rfl,
    show (32 - 0) * 0x10000 = 0x200000 from rfl]
  fperm hm2

private theorem ul7w_ctor_mono {H H' : LkHeapMap} (hSub : H ⊆_heap H') {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hpNs, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hpay', ht', hoth', _⟩ := hSub p o trivial ho
    exact ⟨hp0, hpNs, Or.inl ⟨o', ho', by rw [ht', ht], by rw [hoth', hoth], by rw [hpay', hpay]⟩⟩
  · cases hp

private theorem ul7w_cval_mono {H H' : LkHeapMap} (hSub : H ⊆_heap H') {p : BitVec 64}
    {cv : LkConstantVal} (h : cv.Realizes H LkPersistMap.empty p) :
    cv.Realizes H' LkPersistMap.empty p := by
  rcases cv with ⟨nm, lps, ty⟩
  obtain ⟨np, lp, tp, hc, hnm, hlps, hty⟩ := h
  exact ⟨np, lp, tp, ul7w_ctor_mono hSub hc, liveNameIn_mono hSub hnm,
    liveLpsIn_mono hSub hlps, liveExprIn_mono hSub hty⟩

private theorem ul7w_build_false_ind {F : Mem 64 → Prop} {m : Mem 64}
    (hB0 : Ul7BuildInv 0 [] AllocMap.empty LkHeapMap.empty [] F m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (H : LkHeapMap) (addrs : List (BitVec 64))
      (m' : Mem 64) (pNmF pAllF pCiF : BitVec 64),
      LiveNameIn H pNmF lkNmFalseW ∧ LiveLpsIn H pAllF [lkNmFalseW] ∧
      LiveCInfoIn H pCiF (.inductInfo lkFalseIndValW) ∧
      Ul7BuildInv 7 regs live H addrs F m' := by
  have hNat0 : ∀ H, LiveNatIn H 1#64 0 := fun _ => Or.inl (Or.inl ⟨by decide, rfl⟩)
  -- 1. "False" string + `lkNmFalseW`
  obtain ⟨pStrF, r1, l1, H1, a1, m1, hStrF, _, hB1⟩ :=
    ul7w_push_str (by decide) hB0 [70, 97, 108, 115, 101] (by decide)
  obtain ⟨pNmF, r2, l2, H2, a2, m2, hC2, hSub2, hB2⟩ :=
    ul7w_push_ctor (by decide) hB1 1 [1#64, pStrF] (scalarToBytes i64 lkNmFalseW.hash)
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 2 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hNmF2 : LiveNameIn H2 pNmF lkNmFalseW :=
    ⟨1#64, pStrF, hC2, rfl, liveStrIn_mono hSub2 hStrF⟩
  -- 2. `[lkNmFalseW]`
  obtain ⟨pAllF, r3, l3, H3, a3, m3, hC3, hSub3, hB3⟩ :=
    ul7w_push_ctor (by decide) hB2 1 [pNmF, 1#64] []
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide) (show 8 + 2 * 8 + 0 ≤ 128 by decide)
  have hNmF3 := liveNameIn_mono hSub3 hNmF2
  have hAllF3 : LiveLpsIn H3 pAllF [lkNmFalseW] := ⟨pNmF, 1#64, hC3, hNmF3, rfl⟩
  -- 3. `.sort .zero`
  obtain ⟨pSort0, r4, l4, H4, a4, m4, hC4, hSub4, hB4⟩ :=
    ul7w_push_ctor (by decide) hB3 3 [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)
      (by decide) (show 1 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 1 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hNmF4 := liveNameIn_mono hSub4 hNmF3
  have hAllF4 := liveLpsIn_mono hSub4 hAllF3
  have hSort04 : LiveExprIn H4 pSort0 (.sort .zero) :=
    ⟨1#64, hC4, rfl,
     by simp only [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]; decide⟩
  -- 4. `ConstantVal`, `InductiveVal`, `ConstInfo.inductInfo`
  obtain ⟨pCvF, r5, l5, H5, a5, m5, hC5, hSub5, hB5⟩ :=
    ul7w_push_ctor (by decide) hB4 0 [pNmF, 1#64, pSort0] []
      (by decide) (show 3 ≤ lkMaxCtorNumObjs by decide) (show 8 + 3 * 8 + 0 ≤ 128 by decide)
  have hNmF5 := liveNameIn_mono hSub5 hNmF4
  have hAllF5 := liveLpsIn_mono hSub5 hAllF4
  have hCvF5 : lkFalseIndValW.toConstantVal.Realizes H5 LkPersistMap.empty pCvF :=
    ⟨pNmF, 1#64, pSort0, hC5, hNmF5, rfl, liveExprIn_mono hSub5 hSort04⟩
  obtain ⟨pIvF, r6, l6, H6, a6, m6, hC6, hSub6, hB6⟩ :=
    ul7w_push_ctor (by decide) hB5 0 [pCvF, 1#64, 1#64, pAllF, 1#64, 1#64] [0, 0, 0, 0, 0, 0, 1]
      (by decide) (show 6 ≤ lkMaxCtorNumObjs by decide) (show 8 + 6 * 8 + 7 ≤ 128 by decide)
  have hNmF6 := liveNameIn_mono hSub6 hNmF5
  have hAllF6 := liveLpsIn_mono hSub6 hAllF5
  obtain ⟨pCiF, r7, l7, H7, a7, m7, hC7, hSub7, hB7⟩ :=
    ul7w_push_ctor (by decide) hB6 5 [pIvF] []
      (by decide) (show 1 ≤ lkMaxCtorNumObjs by decide) (show 8 + 1 * 8 + 0 ≤ 128 by decide)
  have hCiF7 : LiveCInfoIn H7 pCiF (.inductInfo lkFalseIndValW) :=
    ⟨pIvF, hC7, ⟨rfl, pCvF, 1#64, 1#64, pAllF, 1#64, 1#64,
      ul7w_ctor_mono hSub7 hC6, ul7w_cval_mono (LkHeapLe.trans hSub6 hSub7) hCvF5,
      hNat0 H7, hNat0 H7, liveLpsIn_mono hSub7 hAllF6, rfl, hNat0 H7⟩⟩
  exact ⟨r7, l7, H7, a7, m7, pNmF, pAllF, pCiF,
    liveNameIn_mono hSub7 hNmF6, liveLpsIn_mono hSub7 hAllF6, hCiF7, hB7⟩

private theorem ul7w_build_false_rec_ty {k : Nat} {regs : List RegionEntry} {live : AllocMap}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {pNmF : BitVec 64} (hk : k + 18 ≤ 32) (hB : Ul7BuildInv k regs live H addrs F m)
    (hNmF : LiveNameIn H pNmF lkNmFalseW) :
    ∃ (regs' : List RegionEntry) (live' : AllocMap) (H' : LkHeapMap) (addrs' : List (BitVec 64))
      (m' : Mem 64) (pNmRec pLpsU pRecTy : BitVec 64),
      (H ⊆_heap H') ∧ LiveNameIn H' pNmRec lkNmFalseRecW ∧ LiveLpsIn H' pLpsU [lkNmUW] ∧
      LiveExprIn H' pRecTy lkFalseRecExprW ∧
      Ul7BuildInv (k + 18) regs' live' H' addrs' F m' := by
  have hNat0 : ∀ Hx, LiveNatIn Hx 1#64 0 := fun _ => Or.inl (Or.inl ⟨by decide, rfl⟩)
  have hNat1 : ∀ Hx, LiveNatIn Hx 3#64 1 := fun _ => Or.inl (Or.inl ⟨by decide, rfl⟩)
  have hRecBytes : "rec".toUTF8.toList = [114, 101, 99] := by
    rw [byteArray_toList_eq_data_toList]; decide
  -- 1-2: "rec" + `lkNmFalseRecW`
  obtain ⟨pStrR, r1, l1, H1, a1, m1, hStrR, hS1, hB1⟩ :=
    ul7w_push_str (by omega) hB [114, 101, 99] (by decide)
  obtain ⟨pNmRec, r2, l2, H2, a2, m2, hC2, hS2, hB2⟩ :=
    ul7w_push_ctor (by omega) hB1 1 [pNmF, pStrR] (scalarToBytes i64 lkNmFalseRecW.hash)
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 2 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hS02 := LkHeapLe.trans hS1 hS2
  have hNmRec2 : LiveNameIn H2 pNmRec lkNmFalseRecW :=
    ⟨pNmF, pStrR, hC2, liveNameIn_mono hS02 hNmF, hRecBytes.symm ▸ liveStrIn_mono hS2 hStrR⟩
  -- 3-5: "u" + `lkNmUW` + `[lkNmUW]`
  obtain ⟨pStrU, r3, l3, H3, a3, m3, hStrU, hS3, hB3⟩ :=
    ul7w_push_str (by omega) hB2 [0x75] (by decide)
  obtain ⟨pNmU, r4, l4, H4, a4, m4, hC4, hS4, hB4⟩ :=
    ul7w_push_ctor (by omega) hB3 1 [1#64, pStrU] (scalarToBytes i64 lkNmUW.hash)
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 2 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hNmU4 : LiveNameIn H4 pNmU lkNmUW := ⟨1#64, pStrU, hC4, rfl, liveStrIn_mono hS4 hStrU⟩
  obtain ⟨pLpsU, r5, l5, H5, a5, m5, hC5, hS5, hB5⟩ :=
    ul7w_push_ctor (by omega) hB4 1 [pNmU, 1#64] []
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide) (show 8 + 2 * 8 + 0 ≤ 128 by decide)
  have hS25 := LkHeapLe.trans (LkHeapLe.trans hS3 hS4) hS5
  have hLpsU5 : LiveLpsIn H5 pLpsU [lkNmUW] := ⟨pNmU, 1#64, hC5, liveNameIn_mono hS5 hNmU4, rfl⟩
  -- 6-7: `.param lkNmUW` + `.sort (.param lkNmUW)`
  obtain ⟨pLvlU, r6, l6, H6, a6, m6, hC6, hS6, hB6⟩ :=
    ul7w_push_ctor (by omega) hB5 4 [pNmU] (scalarToBytes i64 (LkLevel.param lkNmUW).data)
      (by decide) (show 1 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 1 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hLvlU6 : LiveLevelIn H6 pLvlU (.param lkNmUW) :=
    ⟨pNmU, hC6, liveNameIn_mono (LkHeapLe.trans hS5 hS6) hNmU4⟩
  obtain ⟨pSortU, r7, l7, H7, a7, m7, hC7, hS7, hB7⟩ :=
    ul7w_push_ctor (by omega) hB6 3 [pLvlU] (scalarToBytes i64 (LkExpr.sort (.param lkNmUW)).data)
      (by decide) (show 1 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 1 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hS57 := LkHeapLe.trans hS6 hS7
  have hSortU7 : LiveExprIn H7 pSortU (.sort (.param lkNmUW)) :=
    ⟨pLvlU, hC7, liveLevelIn_mono hS7 hLvlU6,
     by simp only [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]; decide⟩
  -- 8: `.const lkNmFalseW []`
  obtain ⟨pConstF, r8, l8, H8, a8, m8, hC8, hS8, hB8⟩ :=
    ul7w_push_ctor (by omega) hB7 4 [pNmF, 1#64]
      (scalarToBytes i64 (LkExpr.const lkNmFalseW []).data)
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 2 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hS08 := LkHeapLe.trans (LkHeapLe.trans (LkHeapLe.trans hS02 hS25) hS57) hS8
  have hConstF8 : LiveExprIn H8 pConstF (.const lkNmFalseW []) :=
    ⟨pNmF, 1#64, hC8, liveNameIn_mono hS08 hNmF, rfl, fun _ h => by cases h⟩
  -- 9-10: "t" + `nmT`
  let nmT : LkName := .str .anonymous [116]
  obtain ⟨pStrT, r9, l9, H9, a9, m9, hStrT, hS9, hB9⟩ :=
    ul7w_push_str (by omega) hB8 [116] (by decide)
  obtain ⟨pNmT, r10, l10, H10, a10, m10, hC10, hS10, hB10⟩ :=
    ul7w_push_ctor (by omega) hB9 1 [1#64, pStrT] (scalarToBytes i64 nmT.hash)
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 2 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hS810 := LkHeapLe.trans hS9 hS10
  have hNmT10 : LiveNameIn H10 pNmT nmT := ⟨1#64, pStrT, hC10, rfl, liveStrIn_mono hS10 hStrT⟩
  -- 11: `eForall1 := .forallE nmT (.const lkNmFalseW []) (.sort (.param lkNmUW)) .default`
  let eF1 : LkExpr := .forallE nmT (.const lkNmFalseW []) (.sort (.param lkNmUW)) .default
  obtain ⟨pF1, r11, l11, H11, a11, m11, hC11, hS11, hB11⟩ :=
    ul7w_push_ctor (by omega) hB10 7 [pNmT, pConstF, pSortU]
      (scalarToBytes i64 eF1.data ++ [LkBinderInfo.default.toU8.toNat.toUInt8])
      (by decide) (show 3 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 3 * 8 + (scalarToBytes i64 _ ++ [_]).length ≤ 128
          rw [List.length_append, scalarToBytes_length]; decide)
  have hS711 := LkHeapLe.trans (LkHeapLe.trans hS8 hS810) hS11
  have hF1_11 : LiveExprIn H11 pF1 eF1 :=
    ⟨pNmT, pConstF, pSortU, hC11, liveNameIn_mono hS11 hNmT10,
     liveExprIn_mono (LkHeapLe.trans hS810 hS11) hConstF8, liveExprIn_mono hS711 hSortU7⟩
  -- 12-14: `.bvar 0`, `.bvar 1`, `.app (.bvar 1) (.bvar 0)`
  obtain ⟨pBv0, r12, l12, H12, a12, m12, hC12, hS12, hB12⟩ :=
    ul7w_push_ctor (by omega) hB11 0 [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data)
      (by decide) (show 1 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 1 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hBv0_12 : LiveExprIn H12 pBv0 (.bvar 0) := ⟨1#64, hC12, hNat0 H12, by decide⟩
  obtain ⟨pBv1, r13, l13, H13, a13, m13, hC13, hS13, hB13⟩ :=
    ul7w_push_ctor (by omega) hB12 0 [3#64] (scalarToBytes i64 (LkExpr.bvar 1).data)
      (by decide) (show 1 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 1 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hBv1_13 : LiveExprIn H13 pBv1 (.bvar 1) := ⟨3#64, hC13, hNat1 H13, by decide⟩
  obtain ⟨pApp, r14, l14, H14, a14, m14, hC14, hS14, hB14⟩ :=
    ul7w_push_ctor (by omega) hB13 5 [pBv1, pBv0]
      (scalarToBytes i64 (LkExpr.app (.bvar 1) (.bvar 0)).data)
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 2 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hS1114 := LkHeapLe.trans (LkHeapLe.trans hS12 hS13) hS14
  have hApp14 : LiveExprIn H14 pApp (.app (.bvar 1) (.bvar 0)) :=
    ⟨pBv1, pBv0, hC14, liveExprIn_mono hS14 hBv1_13,
     liveExprIn_mono (LkHeapLe.trans hS13 hS14) hBv0_12⟩
  -- 15: `eForall2 := .forallE nmT (.const lkNmFalseW []) (.app (.bvar 1) (.bvar 0)) .default`
  let eF2 : LkExpr := .forallE nmT (.const lkNmFalseW []) (.app (.bvar 1) (.bvar 0)) .default
  obtain ⟨pF2, r15, l15, H15, a15, m15, hC15, hS15, hB15⟩ :=
    ul7w_push_ctor (by omega) hB14 7 [pNmT, pConstF, pApp]
      (scalarToBytes i64 eF2.data ++ [LkBinderInfo.default.toU8.toNat.toUInt8])
      (by decide) (show 3 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 3 * 8 + (scalarToBytes i64 _ ++ [_]).length ≤ 128
          rw [List.length_append, scalarToBytes_length]; decide)
  have hS1015 := LkHeapLe.trans (LkHeapLe.trans hS11 hS1114) hS15
  have hF2_15 : LiveExprIn H15 pF2 eF2 :=
    ⟨pNmT, pConstF, pApp, hC15, liveNameIn_mono hS1015 hNmT10,
     liveExprIn_mono (LkHeapLe.trans hS810 hS1015) hConstF8, liveExprIn_mono hS15 hApp14⟩
  -- 16-18: "m" + `nmM` + `lkFalseRecExprW`
  let nmM : LkName := .str .anonymous [109]
  obtain ⟨pStrM, r16, l16, H16, a16, m16, hStrM, hS16, hB16⟩ :=
    ul7w_push_str (by omega) hB15 [109] (by decide)
  obtain ⟨pNmM, r17, l17, H17, a17, m17, hC17, hS17, hB17⟩ :=
    ul7w_push_ctor (by omega) hB16 1 [1#64, pStrM] (scalarToBytes i64 nmM.hash)
      (by decide) (show 2 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 2 * 8 + (scalarToBytes i64 _).length ≤ 128; rw [scalarToBytes_length]; decide)
  have hNmM17 : LiveNameIn H17 pNmM nmM := ⟨1#64, pStrM, hC17, rfl, liveStrIn_mono hS17 hStrM⟩
  obtain ⟨pRecTy, r18, l18, H18, a18, m18, hC18, hS18, hB18⟩ :=
    ul7w_push_ctor (by omega) hB17 7 [pNmM, pF1, pF2]
      (scalarToBytes i64 lkFalseRecExprW.data ++ [LkBinderInfo.implicit.toU8.toNat.toUInt8])
      (by decide) (show 3 ≤ lkMaxCtorNumObjs by decide)
      (by change 8 + 3 * 8 + (scalarToBytes i64 _ ++ [_]).length ≤ 128
          rw [List.length_append, scalarToBytes_length]; decide)
  have hS1518 := LkHeapLe.trans (LkHeapLe.trans hS16 hS17) hS18
  have hS1118 := LkHeapLe.trans (LkHeapLe.trans hS1114 hS15) hS1518
  have hS518 := LkHeapLe.trans (LkHeapLe.trans hS57 hS711) hS1118
  have hS218 := LkHeapLe.trans hS25 hS518
  have hS018 := LkHeapLe.trans hS02 hS218
  have hRecTy18 : LiveExprIn H18 pRecTy lkFalseRecExprW :=
    ⟨pNmM, pF1, pF2, hC18, liveNameIn_mono hS18 hNmM17,
     liveExprIn_mono hS1118 hF1_11, liveExprIn_mono hS1518 hF2_15⟩
  exact ⟨r18, l18, H18, a18, m18, pNmRec, pLpsU, pRecTy, hS018,
    liveNameIn_mono hS218 hNmRec2, liveLpsIn_mono hS518 hLpsU5, hRecTy18, hB18⟩

private theorem ul7w_env2_mem (pEntries pNm1 h1 pCi1 pNm2 h2 pCi2 : BitVec 64) :
    let slots : List LkEnvEntryVal :=
      [⟨pNm1, h1, pCi1, 1#64⟩, ⟨pNm2, h2, pCi2, 1#64⟩]
    (∃ mEnv,
      (lkEnvStructMem witEnv pEntries 2#64 2#64 0#64 0#32 0#32 ⋆
       cell64 (witEnv + 40#64) 0#64 ⋆ cell64 (witEnv + 48#64) 0#64 ⋆
       cell64 (witEnv + 56#64) 0#64) mEnv ∧ region witEnv 64 mEnv) ∧
    (∃ mSlots, lkEnvEntriesMem pEntries slots mSlots ∧ region pEntries 64 mSlots) := by
  intro slots
  constructor
  · let b1 := bytes64 [pEntries, 2#64, 2#64, 0#64]
    let b2 := bytesOf (t := i32) [0#32, 0#32]
    let b3 := bytes64 [0#64, 0#64, 0#64]
    let bs := b1 ++ b2 ++ b3
    have hl1 : b1.length = 32 := by simp [b1, bytes64_length]
    have hl2 : b2.length = 8 := by simp [b2, bytesOf_length, Ty.bytes, Ty.size]
    have hl3 : b3.length = 24 := by simp [b3, bytes64_length]
    refine ⟨bs.At witEnv, ?_, ⟨bs, by simp [bs, hl1, hl2, hl3], rfl⟩⟩
    have hA1 : (cell64 witEnv pEntries ⋆ cell64 (witEnv + 8#64) 2#64 ⋆
        cell64 (witEnv + 16#64) 2#64 ⋆ cell64 (witEnv + 24#64) 0#64) (b1.At witEnv) := by
      have h := array64_bytes witEnv [pEntries, 2#64, 2#64, 0#64] (by simp)
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
      have e1 : witEnv + 8#64 + 8#64 = witEnv + 16#64 := by decide
      have e2 : witEnv + 16#64 + 8#64 = witEnv + 24#64 := by decide
      change (cell64 witEnv _ ⋆ (cell64 (witEnv + 8#64) _ ⋆ (cell64 (witEnv + 8#64 + 8#64) _ ⋆
        cell64 (witEnv + 8#64 + 8#64 + 8#64) _))) _ at h
      rw [e1, e2] at h; fperm h
    have hA2 : (cell (t := i32) (witEnv + 32#64) 0#32 ⋆ cell (t := i32) (witEnv + 36#64) 0#32)
        (b2.At (witEnv + 32#64)) := by
      have h := array_bytes (t := i32) (witEnv + 32#64) [0#32, 0#32] (by simp [Ty.bytes, Ty.size])
      rw [array_cons, array_cons, array_nil, sep_emp] at h
      have e1 : witEnv + 32#64 + 4#64 = witEnv + 36#64 := by decide
      simpa only [Ty.bytes, Ty.size, e1] using h
    have hA3 : (cell64 (witEnv + 40#64) 0#64 ⋆ cell64 (witEnv + 48#64) 0#64 ⋆
        cell64 (witEnv + 56#64) 0#64) (b3.At (witEnv + 40#64)) := by
      have h := array64_bytes (witEnv + 40#64) [0#64, 0#64, 0#64] (by decide)
      rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
      have e1 : witEnv + 40#64 + 8#64 = witEnv + 48#64 := by decide
      have e2 : witEnv + 48#64 + 8#64 = witEnv + 56#64 := by decide
      change (cell64 (witEnv + 40#64) _ ⋆ (cell64 (witEnv + 40#64 + 8#64) _ ⋆
        cell64 (witEnv + 40#64 + 8#64 + 8#64) _)) _ at h
      rw [e1, e2] at h; fperm h
    have h23 := ul7w_at_append_sep (n1 := 8) (n2 := 24) hl2 hl3 (by decide)
      (by decide) hA2 hA3
    have h123 := ul7w_at_append_sep (n1 := 32) (n2 := 32) hl1 (by simp [hl2, hl3]) (by decide)
      rfl hA1 h23
    unfold lkEnvStructMem; dsimp only [bs]; rw [List.append_assoc]; fperm h123
  · let ws := [pNm1, h1, pCi1, 1#64, pNm2, h2, pCi2, 1#64]
    let bs := bytes64 ws
    refine ⟨bs.At pEntries, ?_, ⟨bs, by simp [bs, ws, bytes64_length], rfl⟩⟩
    have h := array64_bytes pEntries ws (by simp [ws])
    rw [array64_cons, array64_cons, array64_cons, array64_cons,
      array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
    dsimp only [slots, lkEnvEntriesMem, LkEnvEntryVal.atPtr]; rw [sep_emp]
    have e1 : pEntries + 8#64 + 8#64 = pEntries + 16#64 := by rw [BitVec.add_assoc]; rfl
    have e2 : pEntries + 16#64 + 8#64 = pEntries + 24#64 := by rw [BitVec.add_assoc]; rfl
    have e3 : pEntries + 24#64 + 8#64 = pEntries + 32#64 := by rw [BitVec.add_assoc]; rfl
    have e4 : pEntries + 32#64 + 8#64 + 8#64 = pEntries + 32#64 + 16#64 := by
      rw [BitVec.add_assoc (pEntries + 32#64)]; rfl
    have e5 : pEntries + 32#64 + 16#64 + 8#64 = pEntries + 32#64 + 24#64 := by
      rw [BitVec.add_assoc (pEntries + 32#64)]; rfl
    change (cell64 pEntries _ ⋆ (cell64 (pEntries + 8#64) _ ⋆ (cell64 (pEntries + 8#64 + 8#64) _ ⋆
      (cell64 (pEntries + 8#64 + 8#64 + 8#64) _ ⋆ (cell64 (pEntries + 8#64 + 8#64 + 8#64 + 8#64) _ ⋆
      (cell64 (pEntries + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) _ ⋆
      (cell64 (pEntries + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) _ ⋆
       cell64 (pEntries + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) _))))))) _ at h
    rw [e1, e2, e3, e4, e5] at h; fperm h

private theorem ul7w_false_post_mem_exists :
    ∃ (H' : LkHeapMap) (m' : Mem 64) (F' : Mem 64 → Prop),
      (SfLiveEnvCore (lkConcreteHeapDen witRt) H' witEnv lkEnvFalseW ⋆
       emp ⋆ SfDeclsArrayMem witSt 1 [] ⋆ emp ⋆ F') m' := by
  have hNat0 : ∀ Hx, LiveNatIn Hx 1#64 0 := fun _ => Or.inl (Or.inl ⟨by decide, rfl⟩)
  have hNat1 : ∀ Hx, LiveNatIn Hx 3#64 1 := fun _ => Or.inl (Or.inl ⟨by decide, rfl⟩)
  obtain ⟨mInit, Rsl, hB0⟩ := ul7w_build_init
  obtain ⟨r7, l7, H7, a7, m7, pNmF, pAllF, pCiF, hNmF7, hAllF7, hCiF7, hB7⟩ :=
    ul7w_build_false_ind hB0
  obtain ⟨r25, l25, H25, a25, m25, pNmRec, pLpsU, pRecTy, hS725, hNmRec25, hLpsU25, hRecTy25,
      hB25⟩ := ul7w_build_false_rec_ty (by decide) hB7 hNmF7
  -- 26-28: `ConstantVal` + `RecursorVal` + `ConstInfo.recInfo` for `False.rec`
  obtain ⟨pCvR, r26, l26, H26, a26, m26, hC26, hS26, hB26⟩ :=
    ul7w_push_ctor (by decide) hB25 0 [pNmRec, pLpsU, pRecTy] []
      (by decide) (show 3 ≤ lkMaxCtorNumObjs by decide) (show 8 + 3 * 8 + 0 ≤ 128 by decide)
  have hCvR26 : lkFalseRecValW.toConstantVal.Realizes H26 LkPersistMap.empty pCvR :=
    ⟨pNmRec, pLpsU, pRecTy, hC26, liveNameIn_mono hS26 hNmRec25,
     liveLpsIn_mono hS26 hLpsU25, liveExprIn_mono hS26 hRecTy25⟩
  obtain ⟨pRvR, r27, l27, H27, a27, m27, hC27, hS27, hB27⟩ :=
    ul7w_push_ctor (by decide) hB26 0 [pCvR, pAllF, 1#64, 1#64, 3#64, 1#64, 1#64] [0, 0]
      (by decide) (show 7 ≤ lkMaxCtorNumObjs by decide) (show 8 + 7 * 8 + 2 ≤ 128 by decide)
  obtain ⟨pCiR, r28, l28, H28, a28, m28, hC28, hS28, hB28⟩ :=
    ul7w_push_ctor (by decide) hB27 7 [pRvR] []
      (by decide) (show 1 ≤ lkMaxCtorNumObjs by decide) (show 8 + 1 * 8 + 0 ≤ 128 by decide)
  have hS2628 := LkHeapLe.trans hS27 hS28
  have hS2528 := LkHeapLe.trans hS26 hS2628
  have hS728 := LkHeapLe.trans hS725 hS2528
  have hNmF28 : LiveNameIn H28 pNmF lkNmFalseW := liveNameIn_mono hS728 hNmF7
  have hCiF28 : LiveCInfoIn H28 pCiF (.inductInfo lkFalseIndValW) := liveCInfoIn_mono hS728 hCiF7
  have hNmR28 : LiveNameIn H28 pNmRec lkNmFalseRecW := liveNameIn_mono hS2528 hNmRec25
  have hCiR28 : LiveCInfoIn H28 pCiR (.recInfo lkFalseRecValW) :=
    ⟨pRvR, hC28, pCvR, pAllF, 1#64, 1#64, 3#64, 1#64, 1#64,
     ul7w_ctor_mono hS28 hC27, ul7w_cval_mono hS2628 hCvR26,
     liveLpsIn_mono hS728 hAllF7, hNat0 H28, hNat0 H28, hNat1 H28, hNat0 H28, rfl⟩
  -- Assemble `LkLiveHeapInvCore witRt H28` and 2-slot `lkEnvLiveMem H28 witEnv lkEnvFalseW`!
  rcases hB28 with ⟨_, _, _, hnd, hdom, hobj, F_slack, hm28⟩
  obtain ⟨⟨mEnv, hEnvM, hEnvR⟩, ⟨mSlots, hSlotsM, hSlotsR⟩⟩ :=
    ul7w_env2_mem 0x11000#64 pNmF lkNmFalseW.hash pCiF pNmRec lkNmFalseRecW.hash pCiR
  obtain ⟨m29, hm29⟩ := region_replace_w (by fperm hm28) mEnv hEnvM hEnvR
  obtain ⟨m30, hm30⟩ := region_replace_w (by fperm hm29) mSlots hSlotsM hSlotsR
  have hNeFR : lkNmFalseW ≠ lkNmFalseRecW := fun h => by cases h
  have hFindF : lkEnvFalseW.find? lkNmFalseW = some (.inductInfo lkFalseIndValW) := by
    simp only [lkEnvFalseW, LkEnv.find?, List.find?_cons, beq_self_eq_true, Option.map_some]
  have hFindR : lkEnvFalseW.find? lkNmFalseRecW = some (.recInfo lkFalseRecValW) := by
    have hbf : (lkNmFalseW == lkNmFalseRecW) = false := beq_eq_false_iff_ne.mpr hNeFR
    simp only [lkEnvFalseW, LkEnv.find?, List.find?_cons, hbf, beq_self_eq_true, Option.map_some]
  let slots : List LkEnvEntryVal :=
    [⟨pNmF, lkNmFalseW.hash, pCiF, 1#64⟩, ⟨pNmRec, lkNmFalseRecW.hash, pCiR, 1#64⟩]
  have hCoreToLive : ∀ mx, (MultiHeapInv witRt r28 l28 ⋆
      lkRtMetaMem witRt
        { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
        , liveMpzLimbs := 0, oomDrops := 0 } ⋆
      lkHeapObjsMem H28 a28) mx → LkLiveHeapInvCore witRt H28 mx :=
    fun _ hx => ⟨r28, l28, _, a28, hnd, hdom, hobj, hx⟩
  have hEnvToLive : ∀ mx, (lkEnvStructMem witEnv 0x11000#64 2#64 2#64 0#64 0#32 0#32 ⋆
      cell64 (witEnv + 40#64) 0#64 ⋆ cell64 (witEnv + 48#64) 0#64 ⋆
      cell64 (witEnv + 56#64) 0#64 ⋆ lkEnvEntriesMem 0x11000#64 slots) mx →
      lkEnvLiveMem H28 witEnv lkEnvFalseW mx := fun _ hx => by
    refine ⟨by decide, 0x11000#64, 2#64, 2#64, 0#64, 0#64, 0#64, 0#32, 0#32, slots,
      by decide, rfl, rfl, fun _ => by decide, ?_, ?_, ?_⟩
    · intro ent hent _
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hent
      rcases hent with rfl | rfl
      · exact ⟨lkNmFalseW, .inductInfo lkFalseIndValW, hNmF28, rfl, hCiF28, rfl, hFindF⟩
      · exact ⟨lkNmFalseRecW, .recInfo lkFalseRecValW, hNmR28, rfl, hCiR28, rfl, hFindR⟩
    · intro nm ci hfind
      unfold lkEnvFalseW LkEnv.find? at hfind; simp only [List.find?_cons] at hfind
      by_cases h1 : lkNmFalseW == nm
      · rw [h1] at hfind; simp only [Option.map_some, Option.some.injEq] at hfind; subst hfind
        have hEq : lkNmFalseW = nm := beq_iff_eq.mp h1; subst hEq
        exact ⟨⟨pNmF, lkNmFalseW.hash, pCiF, 1#64⟩, List.mem_cons_self,
          (show (1#64 : BitVec 64) &&& 3#64 = 1#64 by decide), hNmF28, rfl, hCiF28⟩
      · simp only [Bool.not_eq_true] at h1; rw [h1] at hfind
        by_cases h2 : lkNmFalseRecW == nm
        · rw [h2] at hfind; simp only [Option.map_some, Option.some.injEq] at hfind; subst hfind
          have hEq : lkNmFalseRecW = nm := beq_iff_eq.mp h2; subst hEq
          exact ⟨⟨pNmRec, lkNmFalseRecW.hash, pCiR, 1#64⟩,
            List.mem_cons_of_mem _ List.mem_cons_self,
            (show (1#64 : BitVec 64) &&& 3#64 = 1#64 by decide), hNmR28, rfl, hCiR28⟩
        · simp only [Bool.not_eq_true] at h2; rw [h2] at hfind; simp at hfind
    · rw [ite_eq_right (by decide : (2#64 : BitVec 64) ≠ 0#64)]; exact hx
  have hGrouped : ((MultiHeapInv witRt r28 l28 ⋆
      lkRtMetaMem witRt
        { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
        , liveMpzLimbs := 0, oomDrops := 0 } ⋆
      lkHeapObjsMem H28 a28) ⋆
      ((lkEnvStructMem witEnv 0x11000#64 2#64 2#64 0#64 0#32 0#32 ⋆
        cell64 (witEnv + 40#64) 0#64 ⋆ cell64 (witEnv + 48#64) 0#64 ⋆
        cell64 (witEnv + 56#64) 0#64 ⋆ lkEnvEntriesMem 0x11000#64 slots) ⋆
       (region (BitVec.ofNat 64 (0x20000 + 28 * 0x10000)) ((32 - 28) * 0x10000) ⋆
        F_slack ⋆ Rsl))) m30 := by fperm hm30
  have hLive30 : (LkLiveHeapInvCore witRt H28 ⋆
      (lkEnvLiveMem H28 witEnv lkEnvFalseW ⋆
       (region (BitVec.ofNat 64 (0x20000 + 28 * 0x10000)) ((32 - 28) * 0x10000) ⋆
        F_slack ⋆ Rsl))) m30 :=
    sep_mono hCoreToLive (sep_mono_r (fun _ h => sep_mono hEnvToLive h) hGrouped)
  have hArrNil : SfDeclsArrayMem witSt 1 [] = emp := by
    funext mx; apply propext
    exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
  refine ⟨H28, m30, region (BitVec.ofNat 64 (0x20000 + 28 * 0x10000)) ((32 - 28) * 0x10000) ⋆
    F_slack ⋆ Rsl, ?_⟩
  dsimp only [SfLiveEnvCore, lkConcreteHeapDen]
  rw [hArrNil]; fperm hLive30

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
constructs a strictly-positive (`rc = 0#32` ONLY, zero error-branch shortcut!)
`SfLoopStepSoundPrefixGuided` step spec `S_step` advancing `SfDeclLoopInvExt (witKissat0PrefixInv
idx)` across `[witFalseIndDecl]` (`bs_kissat_decls[0]`) to a concrete finite-`Mem 64`
`lkEnvFalseW` post-state `m'`, runs `sfDeclLoop_prefixGuided_sound` LIVE on concrete `m0` through
`idx = 1, []`, and extracts `rc = 0#32 ∧ SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧
SfStreamSoundCastB8`! -/
theorem wit_castB7_live_loop_false_prefixGuided :
    ∃ (m0 : Mem 64) (pDecl : BitVec 64)
      (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SpecMono S_step ∧
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧
          SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8) := by
  obtain ⟨m0, H0, pDecl, F0, _, hLiveList, hm0, hInv0⟩ := wit_castB7_empty_heap_mem
  let S_step : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun (_, _, _, p, _, _, ()) _ Q _ =>
    ∃ (H' : LkHeapMap) (m' : Mem 64) (F' : Mem 64 → Prop),
      p = pDecl ∧
      (SfLiveEnvCore (lkConcreteHeapDen witRt) H' witEnv lkEnvFalseW ⋆
       emp ⋆ SfDeclsArrayMem witSt 1 [] ⋆ emp ⋆ F') m' ∧
      Q (0#32, ()) m'
  have hMono : SpecMono S_step := by
    rintro ⟨_, _, _, p, _, _, ⟨⟩⟩ _ Q1 Q2 _ _ ⟨H', m', F', hp, hm', hq⟩ hi
    exact ⟨H', m', F', hp, hm', hi _ _ hq⟩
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
    rcases hPre with ⟨H', m', F', hp, hm', hQ0⟩
    refine ⟨H', m', F', hp, hm', hQ0, fun _ => ?_⟩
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
  obtain ⟨H', m', F', hm'⟩ := ul7w_false_post_mem_exists
  have hPreLoop : lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
      (fun (rc, ()) _ => rc = 0#32) := by
    dsimp only [lkSfDeclLoopSpec, lkCps]
    refine ⟨⟨SfDeclsArrayMem witSt 1 [] ⋆ LkLiveHeapInvCore witRt H0 ⋆
        lkEnvLiveMem H0 witEnv {} ⋆ F0, ?_⟩, H', m', F', rfl, hm', ?_⟩
    · have hSplit : (SfDeclsArrayMem witSt 0 [pDecl] ⋆
          (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 witEnv {} ⋆ F0)) m0 := by fperm hm0
      have hC := sep_mono (P := SfDeclsArrayMem witSt 0 [pDecl])
        (P' := cell64 (witSt + BitVec.ofNat 64 (0 * 8)) pDecl ⋆ SfDeclsArrayMem witSt 1 [])
        (fun _ ha => sfDeclsArrayMem_cons_split ha) hSplit
      fperm hC
    · dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  have hOut := sfDeclLoop_prefixGuided_sound (dsAll := [witFalseIndDecl])
    (PrefixInv := witKissat0PrefixInv) hMono hStep 0 [pDecl] [pDecl] [witFalseIndDecl]
    VBudget.empty VBudget.empty VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
    {} Spec.VEnv.empty H0 F0 m0 (fun (rc, ()) _ => rc = 0#32) (Nat.zero_le _) rfl rfl hSup1
    ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩
    (.empty rfl (fun _ _ h => h)) hPol1 hInvP0 hLiveList trivial hMemLoop hPreLoop
  refine ⟨m0, pDecl, S_step, hMono, hStep, lkSfDeclLoopSpec_mono hMono hOut ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hrc0, hRes⟩
  obtain ⟨_, _, _, _, _, _, _, hInvF, _, _, _, _, hSound8⟩ := hRes hrc0
  exact ⟨hrc0, sfDeclLoopInvExt_to_streamSoundCastB7Ext hInvF, hSound8⟩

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
    -- (D) Non-vacuous `sfStreamDefP0` policy + projection to `sfUnivStepNativePostCastB`
    --     AND `sfUnivNativePostCastB` via `SfBytesSoundCastB7Ext` (which mirrors upstream
    --     `SfStreamSoundCastB8`, packaging decoded `ds` + existential `SfStreamSoundCastB7Ext`
    --     rather than indexing by `ds`; full `dsAll`-to-`lkenv'` coupling is carried by
    --     `sfDeclLoop_prefixGuided_sound` via `PrefixInv dsAll.length`)!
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
  -- Note: `SfBytesSoundCastB7Ext` mirrors upstream `SfStreamSoundCastB8` (not indexed by `ds`);
  -- full `dsAll`-to-`lkenv'` coupling is carried by `sfDeclLoop_prefixGuided_sound` via
  -- `PrefixInv dsAll.length`.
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
`rc = 0#32` `sfDeclLoop_prefixGuided_sound` execution on finite `Mem 64` (`empty → False` through
`idx = 1, []`), full 6-decl `bs_kissat` prefix (`ocKissat6 ≠ False`), and projection to
`sfUnivStepNativePostCastB` & `sfUnivNativePostCastB` on `#[bs_kissat, mv_kissat]` (noting that
`SfBytesSoundCastB7Ext` mirrors upstream `SfStreamSoundCastB8` and is not indexed by `ds`, whereas
`sfDeclLoop_prefixGuided_sound` carries `PrefixInv dsAll.length` for full `dsAll`-to-`lkenv'`
coupling)! -/
theorem nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp :
    -- (A) Exact `bs_kissat` decode & non-vacuous step-indexed policy!
    (sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
     bs_kissat_decls[0]? = some witFalseIndDecl ∧
     sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat) ∧
    -- (B) Live `rc = 0#32` `sfDeclLoop_prefixGuided_sound` execution on concrete `m0`
    --     (`empty → False` through `idx = 1, []`) with NON-VACUOUS `False` consistency!
    (∃ (m0 : Mem 64) (pDecl : BitVec 64)
      (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧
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
    -- (D) `SfBytesSoundCastB7Ext` + projection to `sfUnivStepNativePostCastB` AND
    --     `sfUnivNativePostCastB` on `#[bs_kissat, mv_kissat]` (`SfBytesSoundCastB7Ext` mirrors
    --     upstream `SfStreamSoundCastB8` and is not indexed by `ds`; full `dsAll`-to-`lkenv'`
    --     coupling is carried by `sfDeclLoop_prefixGuided_sound` via `PrefixInv dsAll.length`)!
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
  -- Note: `SfBytesSoundCastB7Ext` mirrors upstream `SfStreamSoundCastB8` (not indexed by `ds`);
  -- full `dsAll`-to-`lkenv'` coupling is carried by `sfDeclLoop_prefixGuided_sound` via
  -- `PrefixInv dsAll.length`.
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
