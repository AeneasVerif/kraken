/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Arbitrary-File Headroom-7 `CastB7` Step-Soundness `0`-Hyp Witness
(`SingleFile/UnivTc7StepLeafWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`, `autoImplicit false`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) compile-time
`#eval`-verified **`isForall = false`** `0`-hypothesis concrete `Mem 64` witness exercising:

1. **Concrete Finite-`Mem 64` Live Empty Heap (`wit_univTc7_empty_heap_zero_hyp`):**
   instantiates `sfUnivTc7ExtraInv_empty`, `sfDeclLoopInvExt_empty`,
   `sfDeclLoopInvExt_univ_to_castB7`, and `sfUnivTc7ExtraInv_to_crMetaBaseWfB` on the real mapped
   finite `Mem 64` `m0` from `wit_castB7_empty_heap_mem` (`LkLiveHeapInvCore witRt H0 ⋆
   lkEnvLiveMem H0 witEnv {}`).
2. **Live `sfUnivTc7_step_defn` Execution (`wit_univTc7_step_myId_zero_hyp`):**
   fires `sfUnivTc7_step_defn` directly from `sfUnivTc7ExtraInv_empty` on the universe-polymorphic
   definition `myId.{u} : (α : Sort u) → α → α := fun α x => x`, advancing `DeclAddOutcomeCastB7`,
   `SfMetaIndState7`, `GEnvIndState boundedHierarchy8`, AND `CrMetaBaseWfB` (`∀ v, (∀ i, 1 ≤ v i) →
   CrMetaBaseWfB InBound8 ... v`) with ZERO hypotheses!
3. **Live `0`-Hyp 1-Decl `[pDecl]` (`False`) `sfDeclLoop_prefixGuided_sound` Execution on Mapped
   `Mem 64` (`wit_univTc7_false_gEnvIndState_zero_hyp`, `wit_univTc7_live_loop_false_zero_hyp`,
   `nv_univTc7StepLeaf_zero_hyp`, `isForall = false`):**
   proves `GEnvIndState boundedHierarchy8 budKissat1 envKissat1` via `gEnvIndState_addCustomInduct`
   + `UnivKissatGEnvPure` (`gFalseType`/`gFalseRecVal`), upgrades
   `wit_castB7_live_loop_false_prefixGuided`'s strictly-positive (`rc = 0#32`) 1-decl `[pDecl]`
   (`[witFalseIndDecl]`) live loop spec `S_step` directly to `witUnivTc7FalsePrefixInv` (carrying
   full `sfUnivTc7ExtraInv` = `SfMetaIndState7 ∧ GEnvIndState boundedHierarchy8`), yields
   `rc = 0#32 ∧ SfStreamSoundCastB7Ext (witUnivTc7FalsePrefixInv 1) ∧ SfStreamSoundCastB7Ext
   sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8` on real mapped `Mem 64` `m0`, plus
   `std3Ax_ne_quot_and_notIndTy` across ALL 3 canonical `std3` axioms (`propext`, `Quot.sound`,
   `Classical.choice`)!
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafWitness

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs (lkEnvFalseW)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert (vNameFalse vFalseDecl vFalseDecl_wf)
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfDeclLoopSpec lkSfDeclLoopSpec_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt (SfStreamSoundCastB8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
  (gApps_empty not_mem_empty_gSortCar gApp_gType)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndCustom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
  (envKissat1 budKissat1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
  (falseRecTyK envKissat1_const_eq)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
  (gPropType gFalseType gFalseRecVal gFalse_const_ok gFalseRec_const_ok gFalseRecVal_congr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base hiding SfDeclLoopInvCastB7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
  (lkNmU lkMyIdTy lkMyIdVal vNameMyId vMyIdTy vMyIdVal envMyIdOnly lkenvMyIdOnly)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers (lkMyIdDefnValW)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase
  (witRt witEnv witSt witFalseIndDecl)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
  (wit_castB7_empty_heap_mem wit_castB7_live_loop_false_prefixGuided witKissat0PrefixInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonIndSteps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "Kraken.Arm64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError s!"UnivTc7StepLeafWitness must be arch-free, found ISA imports: {arch}"

public section

/-! ## 1. Concrete Finite-`Mem 64` Live Empty Heap & `myId` `sfUnivTc7_step_defn` Witnesses -/

/-- **`0`-Hyp Concrete Finite-`Mem 64` Live Empty Heap Witness
(`wit_univTc7_empty_heap_zero_hyp`):**
instantiates `sfUnivTc7ExtraInv_empty`, `sfDeclLoopInvExt_empty`, `sfDeclLoopInvExt_univ_to_castB7`,
and `sfUnivTc7ExtraInv_to_crMetaBaseWfB` directly on the real mapped finite `Mem 64` `m0` from
`wit_castB7_empty_heap_mem`! -/
theorem wit_univTc7_empty_heap_zero_hyp :
    ∃ (m0 : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64) (F0 : Mem 64 → Prop),
      LiveDeclIn H0 pDecl witFalseIndDecl ∧
      SfDeclsLiveIn [pDecl] [witFalseIndDecl] H0 ∧
      (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 witEnv {} ⋆
        SfDeclsArrayMem witSt 0 [pDecl] ⋆ F0) m0 ∧
      SfDeclLoopInvExt sfUnivTc7ExtraInv witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      UnivAddIndLoop7Base.SfDeclLoopInvCastB7 sfUnivGEnvIndInv7 witRt witEnv
        VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      (∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound8 VBudget.empty Spec.VEnv.empty v) := by
  obtain ⟨m0, H0, pDecl, F0, hDecl, hLive, hm0, _⟩ := wit_castB7_empty_heap_mem
  have hInv : SfDeclLoopInvExt sfUnivTc7ExtraInv witRt witEnv VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 :=
    sfDeclLoopInvExt_empty sfUnivTc7ExtraInv_empty (by fperm hm0 :
      (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 witEnv {} ⋆
        (SfDeclsArrayMem witSt 0 [pDecl] ⋆ F0)) m0)
  exact ⟨m0, H0, pDecl, F0, hDecl, hLive, hm0, hInv, sfDeclLoopInvExt_univ_to_castB7 hInv,
    fun _ hv => sfUnivTc7ExtraInv_to_crMetaBaseWfB sfUnivTc7ExtraInv_empty hv⟩

/-- **`0`-Hyp Live `sfUnivTc7_step_defn` Execution on `myId.{u}`
(`wit_univTc7_step_myId_zero_hyp`):**
fires `sfUnivTc7_step_defn` directly from `sfUnivTc7ExtraInv_empty` on the universe-polymorphic
definition `myId.{u} : (α : Sort u) → α → α := fun α x => x`, advancing `DeclAddOutcomeCastB7`,
`SfMetaIndState7`, `GEnvIndState boundedHierarchy8`, AND `CrMetaBaseWfB` (`∀ v, (∀ i, 1 ≤ v i) →
CrMetaBaseWfB InBound8 ... v`)! -/
theorem wit_univTc7_step_myId_zero_hyp :
    let okMyId : List Nat → Prop := fun us => us.length = 1 ∧ us.getD 0 0 ≤ 6
    let budSub' := budDefn8Sub VBudget.empty vNameMyId 1 vMyIdTy vMyIdVal okMyId
    let bud' := budDefn8 VBudget.empty vNameMyId 1 vMyIdTy vMyIdVal okMyId
    UnivLoopCastB7Base.DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.defnDecl lkMyIdDefnValW)
      budSub' bud' lkenvMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) ∧
    sfUnivTc7ExtraInv budSub' bud' (fun _ _ _ _ _ _ => False) lkenvMyIdOnly envMyIdOnly ∧
    (∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound8 bud' envMyIdOnly v) := by
  intro okMyId budSub' bud'
  have hAddLk : ({} : LkEnv).addConst (.defnInfo lkMyIdDefnValW) = some lkenvMyIdOnly := rfl
  have htwf : vMyIdTy.WF 1 0 :=
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.lt_succ_self 1⟩
  have hvwf : vMyIdVal.WF 1 0 :=
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.zero_lt_two⟩
  have hNmEq : lkNameToVName lkMyIdDefnValW.toConstantVal.name = vNameMyId := by
    change lkNameToVName (lkStrName1 "myId") = VName.mkStr1 "myId"
    exact lkNameToVName_lkStrName1 "myId"
  have hLenEq : lkMyIdDefnValW.toConstantVal.levelParams.length = 1 := rfl
  have hMyIdAddV : Spec.VEnv.AddDecl Spec.VEnv.empty (.defn vNameMyId 1 vMyIdTy vMyIdVal)
      envMyIdOnly :=
    .defn rfl
      (.forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.forallEDF (.bvar .zero) (.bvar (.succ .zero))))
      (.lamDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.lamDF (.bvar .zero) (.bvar .zero))) htwf hvwf
  have hTrTy : TrExprS Spec.VEnv.empty {} [lkNmU] .empty lkMyIdTy vMyIdTy :=
    .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
      (.forallE (.bvar rfl) (.bvar rfl))
  have hTrVal : TrExprS Spec.VEnv.empty {} [lkNmU] .empty lkMyIdVal vMyIdVal :=
    .lam (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])) (.lam (.bvar rfl) (.bvar rfl))
  have hHooks : RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm
      first
      | exact absurd hm (VName.mkStr1_ne_of_ne (by decide))
      | exact absurd hm (VName.mkStr2_ne_mkStr1 _ _ _)
  have hNotInd : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = vNameMyId → vMyIdTy ≠ decl.indTypeExpr (decl.types[d]'hd) := by
    intro decl d hd _ heq
    unfold VInductDecl.indTypeExpr at heq
    cases hp : decl.params ++ (decl.types[d]'hd).indices with
    | nil => simp [hp, vMyIdTy, VExpr.foralls] at heq
    | cons p1 ps1 =>
      rw [hp] at heq; simp only [vMyIdTy, VExpr.foralls] at heq
      injection heq with _ h1
      cases ps1 with
      | nil => cases h1
      | cons p2 ps2 =>
        injection h1 with _ h2
        cases ps2 with
        | nil => cases h2
        | cons _ _ => cases h2
  have hNeNat : ∀ s : String, vNameMyId ≠ VName.mkStr2 "Nat" s :=
    fun s => VName.mkStr1_ne_mkStr2 "myId" "Nat" s
  have hNatOps' : NatOpsEnvSoundCastB InBound8 bud' envMyIdOnly (fun _ _ _ _ _ _ => False) := by
    refine ⟨fun {op fnm} _ _ hM hne _ => ?_, fun {op fnm} _ _ hM hne _ => ?_⟩
    · have hneN := vName_ne_natStr2_of_ne vNameMyId hNeNat (by
        rcases hM with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
        · exact Or.inl ⟨op, h1⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3)))
      exact absurd (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
        Spec.VEnv.empty, hneN]) hne
    · have hneN := vName_ne_natStr2_of_ne vNameMyId hNeNat (Or.inr (Or.inr (Or.inr ⟨op, hM⟩)))
      exact absurd (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
        Spec.VEnv.empty, hneN]) hne
  have hLit' : StdLitPreludeOk bud' envMyIdOnly := by
    have hNe : ∀ c ∈ [vNameNat, vNameNatZero, vNameNatSucc, vNameString, vNameBoolTrue],
        c ≠ vNameMyId := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact VName.mkStr1_ne_of_ne (by decide)
      · exact VName.mkStr2_ne_mkStr1 _ _ _
      · exact VName.mkStr2_ne_mkStr1 _ _ _
      · exact VName.mkStr1_ne_of_ne (by decide)
      · exact VName.mkStr2_ne_mkStr1 _ _ _
    exact stdLitPreludeOk_of_absent
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
        hNe vNameNat (by simp)])
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
        hNe vNameNatZero (by simp)])
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
        hNe vNameNatSucc (by simp)])
      (by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
        hNe vNameString (by simp)])
      (fun _ hc => by
        simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
          hNe vNameBoolTrue (by simp)] at hc)
  have hRhsSyn : DefnRhsSynOk InBound8 VBudget.empty Spec.VEnv.empty 1 okMyId vMyIdVal vMyIdTy := by
    refine defnRhsSynOk_lam (A := .sort (.param 0)) (b := .lam (.bvar 0) (.bvar 0))
      (B := .forallE (.bvar 0) (.bvar 1)) fun us _ hok => ?_
    have hu6 : us.getD 0 0 ≤ 6 := hok.2
    refine ⟨.succ (.param 0), Nat.zero_lt_one, by change (us.getD 0 0) + 1 ≤ 8; omega,
      .sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
        (by change (us.getD 0 0) + 1 ≤ 8; omega),
      .lamDF (by change us.getD 0 0 ≤ 8; omega) (.bvar .zero) (.bvar .zero)⟩
  have hNoLP : lkExprNoLetProj lkMyIdDefnValW.value := by
    simp [lkMyIdDefnValW, lkMyIdVal, lkExprNoLetProj]
  have hStep := sfUnivTc7_step_defn (okVal := okMyId)
    sfMetaIndState7_empty (gEnvIndState_empty boundedHierarchy8 VBudget.empty) envFreshAligned_empty
    hAddLk rfl hNoLP (by simp [lkMyIdDefnValW, List.Nodup])
    hTrTy hTrVal (by simp [Spec.VEnv.empty])
    (by simpa [hNmEq, hLenEq] using hHooks)
    htwf hvwf (by simp [vMyIdTy, VExpr.hasConst]) (by simp [vMyIdVal, VExpr.hasConst])
    (fun us _ hok => by
      have hu6 : us.getD 0 0 ≤ 6 := hok.2
      exact .lamDF (by change (us.getD 0 0) + 1 ≤ 8; omega)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
          (by change (us.getD 0 0) + 1 ≤ 8; omega))
        (.lamDF (by change us.getD 0 0 ≤ 8; omega) (.bvar .zero) (.bvar .zero)))
    (by simpa [hNmEq, hLenEq, envMyIdOnly, UnivMetaCicWitness.vMyIdDf, VLevel.params]
      using hMyIdAddV)
    (by simpa [hNmEq] using hNotInd)
    (fun us _ hok => by
      have hu6 : us.getD 0 0 ≤ 6 := hok.2
      exact .lamDF (by change (us.getD 0 0) + 1 ≤ 8; omega)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
          (by change (us.getD 0 0) + 1 ≤ 8; omega))
        (.lamDF (by change us.getD 0 0 ≤ 8; omega) (.bvar .zero) (.bvar .zero)))
    (fun us _ hok => by
      have hu6 : us.getD 0 0 ≤ 6 := hok.2
      refine ⟨.imax (.succ (.param 0)) (.imax (.param 0) (.param 0)),
        ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩,
        by
          change VLevel.eval (fun i => us.getD i 0)
            (.imax (.succ (.param 0)) (.imax (.param 0) (.param 0))) ≤ 8
          simp only [VLevel.eval]
          by_cases h0 : us.getD 0 0 = 0
          · simp only [h0, ↓reduceIte]; decide
          · simp only [h0, ↓reduceIte, Nat.max_self]; exact Nat.max_le.mpr ⟨by omega, by omega⟩,
        .forallE (by change (us.getD 0 0) + 1 ≤ 8; omega)
          (by
            change VLevel.eval (fun i => us.getD i 0) (.imax (.param 0) (.param 0)) ≤ 8
            simp only [VLevel.eval]
            by_cases h0 : us.getD 0 0 = 0 <;> simp only [h0, ↓reduceIte, Nat.max_self] <;> omega)
          (.sort Nat.zero_lt_one (by change (us.getD 0 0) + 1 ≤ 8; omega))
          (.forallE (by change us.getD 0 0 ≤ 8; omega) (by change us.getD 0 0 ≤ 8; omega)
            (.bvar .zero) (.bvar (.succ .zero)))⟩)
    hRhsSyn
    (by simpa [hNmEq, hLenEq, bud', envMyIdOnly, UnivMetaCicWitness.vMyIdDf, VLevel.params]
      using hNatOps')
    (by simpa [hNmEq, hLenEq, bud', envMyIdOnly, UnivMetaCicWitness.vMyIdDf, VLevel.params]
      using hLit')
  have hStep' :
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) (.defnDecl lkMyIdDefnValW)
        budSub' bud' lkenvMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) ∧
      sfUnivTc7ExtraInv budSub' bud' (fun _ _ _ _ _ _ => False) lkenvMyIdOnly envMyIdOnly := by
    simpa [hNmEq, hLenEq, budSub', bud', envMyIdOnly, UnivMetaCicWitness.vMyIdDf, VLevel.params]
      using hStep
  exact ⟨hStep'.1, hStep'.2, fun _ hv => sfUnivTc7ExtraInv_to_crMetaBaseWfB hStep'.2 hv⟩

/-! ## 2. `0`-Hyp `GEnvIndState` on `envKissat1` (`False`) & Non-Vacuous 1-Decl Live Loop Witness -/

/-- Prefix invariant for `empty ↦ lkEnvFalseW / envKissat1 / budKissat1` (`witFalseIndDecl`)
carrying full `sfUnivTc7ExtraInv` (`SfMetaIndState7 ∧ GEnvIndState boundedHierarchy8`) at every
step index `idx`. -/
@[expose] def witUnivTc7FalsePrefixInv :
    Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop
  | 0, budSub, bud, oc, lkenv, env =>
      sfUnivTc7ExtraInv budSub bud oc lkenv env ∧
      budSub = VBudget.empty ∧ bud = VBudget.empty ∧
      oc = (fun _ _ _ _ _ _ => False) ∧ lkenv = {} ∧ env = Spec.VEnv.empty
  | _, budSub, bud, oc, lkenv, env =>
      sfUnivTc7ExtraInv budSub bud oc lkenv env ∧
      budSub = budKissat1 ∧ bud = budKissat1 ∧
      oc = (fun _ _ _ _ _ _ => False) ∧ lkenv = lkEnvFalseW ∧ env = envKissat1

/-- **`0`-Hyp `GEnvIndState boundedHierarchy8 budKissat1 envKissat1` Witness
(`wit_univTc7_false_gEnvIndState_zero_hyp`):**
proves `GEnvIndState boundedHierarchy8 budKissat1 envKissat1` via `gEnvIndState_addCustomInduct`
and `UnivKissatGEnvPure`'s `gFalseType`/`gFalseRecVal` semantic realization! -/
theorem wit_univTc7_false_gEnvIndState_zero_hyp :
    GEnvIndState boundedHierarchy8 budKissat1 envKissat1 := by
  have hAllNames : vFalseDecl.allDeclaredNames = [vNameFalse, vNameFalse.mkRec] := rfl
  have hNoDefEqs : vFalseDecl.allDefEqs = [] := by
    simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct,
      VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
      VInductDecl.allCtors, VInductDecl.allCtors.go, vFalseDecl]
  have hneRF : vNameFalse.mkRec ≠ vNameFalse := VName.mkStr2_ne_mkStr1 "False" "rec" "False"
  have hFalseWf : vFalseDecl.WF Spec.VEnv.empty :=
    { nonempty := vFalseDecl_wf.nonempty
      level_wf := vFalseDecl_wf.level_wf
      names_nodup := vFalseDecl_wf.names_nodup
      names_fresh := fun _ _ => rfl
      params_wf := .nil
      indices_wf := fun it hit => by simp [vFalseDecl] at hit; subst hit; exact .nil
      ctors_wf := fun it hit c hc => by simp [vFalseDecl] at hit; subst hit; cases hc
      largeElim_iff := vFalseDecl_wf.largeElim_iff
      isK_iff := vFalseDecl_wf.isK_iff
      synth_closed := vFalseDecl_wf.synth_closed }
  have hNotIndRec : ∀ (decl' : VInductDecl) (d : Nat) (hd : d < decl'.types.length),
      falseRecTyK ≠ decl'.indTypeExpr (decl'.types[d]'hd) := by
    intro decl' d hd heq
    unfold VInductDecl.indTypeExpr at heq
    cases hp : decl'.params ++ (decl'.types[d]'hd).indices with
    | nil => simp [hp, falseRecTyK, VExpr.foralls] at heq
    | cons p1 ps1 =>
      rw [hp] at heq; simp only [falseRecTyK, VExpr.foralls] at heq
      injection heq with _ h1
      cases ps1 with
      | nil => cases h1
      | cons p2 ps2 =>
        injection h1 with _ h2
        cases ps2 with
        | nil => cases h2
        | cons _ _ => cases h2
  have hBudF : budKissat1.okConst vNameFalse [] := by
    simp [budKissat1, addInductBudget, vFalseDecl, VInductDecl.indNames]
  have hBudRec7 : ∀ u, budKissat1.okConst vNameFalse.mkRec [u] → InBound7 u := by
    intro u hok
    have hNe : (vFalseDecl.indNames.contains vNameFalse.mkRec ||
        (vFalseDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
          vNameFalse.mkRec) = false := by
      simp [vFalseDecl, VInductDecl.indNames, hneRF]
    have hMemR : (vFalseDecl.types.map fun it => it.name.mkRec).contains vNameFalse.mkRec = true :=
      by simp [vFalseDecl]
    dsimp only [budKissat1, addInductBudget] at hok
    rw [hNe, hMemR] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    simpa [elimUnivOfRec, vFalseDecl] using hok.2
  refine gEnvIndState_addCustomInduct (gEnvIndState_empty boundedHierarchy8 VBudget.empty)
    { wf := hFalseWf
      no_quot := by
        rw [hAllNames]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨VName.mkStr1_ne_of_ne (by decide), VName.mkStr1_ne_mkStr2 "Quot" "False" "rec"⟩
      old_const := fun _ _ _ hc => by cases hc
      old_defeq := fun _ _ hd => by cases hd
      lam_new := fun _ _ hd => by rw [hNoDefEqs] at hd; cases hd
      ty_equiv_new := fun {c ci ls1 ls2 U v} _ hc hl1 hl2 hw1 hw2 heq hok => by
        change envKissat1.constants c = some ci at hc; rw [envKissat1_const_eq] at hc
        by_cases h1 : c = vNameFalse.mkRec
        · subst h1; rw [ite_eq_left rfl] at hc; injection hc with hci; subst hci
          cases ls1 with
          | nil => simp at hl1
          | cons l1 t1 =>
            cases t1 with
            | cons _ _ => simp at hl1
            | nil =>
              cases ls2 with
              | nil => simp at hl2
              | cons l2 t2 =>
                cases t2 with
                | cons _ _ => simp at hl2
                | nil =>
                  have hw1' : l1.WF U := hw1 l1 List.mem_cons_self
                  have hw2' : l2.WF U := hw2 l2 List.mem_cons_self
                  have heq' : l1.Equiv l2 := by cases heq with | cons h _ => exact h
                  have h7 : l1.eval v ≤ 7 := hBudRec7 (l1.eval v) (by simpa using hok)
                  have hBs : InBound8 (l1.eval v + 1) := by change l1.eval v + 1 ≤ 8; omega
                  have hBl : InBound8 (l1.eval v) := by change l1.eval v ≤ 8; omega
                  have hF : ∀ Γ, HasTypeB InBound8 budKissat1 envKissat1 U v Γ
                      (.const vNameFalse []) (.sort .zero) := fun _ => by
                    have hcF0 : envKissat1.constants vNameFalse = some ⟨0, .sort .zero⟩ := by
                      rw [envKissat1_const_eq, ite_eq_right hneRF.symm, ite_eq_left rfl]
                    exact .constDF hcF0 rfl rfl (fun _ h => by cases h) (fun _ h => by cases h)
                      .nil hBudF
                  have hBim0 : InBound8 ((VLevel.imax .zero (.succ l1)).eval v) :=
                    inBound_imax boundedHierarchy8 (u := .zero) boundedHierarchy8.inBound_zero hBs
                  have hBim1 : InBound8 ((VLevel.imax .zero l1).eval v) :=
                    inBound_imax boundedHierarchy8 (u := .zero) boundedHierarchy8.inBound_zero hBl
                  refine ⟨.imax (.imax .zero (.succ l1)) (.imax .zero l1),
                    inBound_imax boundedHierarchy8 hBim0 hBim1, ?_⟩
                  simp only [falseRecTyK, VExpr.instL, VLevel.inst]
                  exact .forallEDF hBim0 hBim1
                    (.forallEDF boundedHierarchy8.inBound_zero hBs (hF _)
                      (.sortDF hw1' hw2' heq' hBs))
                    (.forallEDF boundedHierarchy8.inBound_zero hBl (hF _)
                      (by
                        have hb1 : IsDefEqB InBound8 budKissat1 envKissat1 U v
                            [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort l1)]
                            (.bvar 1) (.bvar 1) (.forallE (.const vNameFalse []) (.sort l1)) :=
                          .bvar (.succ .zero)
                        have hb0 : IsDefEqB InBound8 budKissat1 envKissat1 U v
                            [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort l1)]
                            (.bvar 0) (.bvar 0) (.const vNameFalse []) :=
                          .bvar .zero
                        exact .appDF hb1 hb0))
        · rw [ite_eq_right h1] at hc
          by_cases h2 : c = vNameFalse
          · subst h2; rw [ite_eq_left rfl] at hc; injection hc with hci; subst hci
            cases ls1 with
            | cons _ _ => simp at hl1
            | nil =>
              cases ls2 with
              | cons _ _ => simp at hl2
              | nil =>
                refine ⟨.succ .zero, by change 1 ≤ 8; omega, ?_⟩
                exact .sortDF trivial trivial (VLevel.equiv_refl _) (by change 1 ≤ 8; omega)
          · rw [ite_eq_right h2] at hc; cases hc
      sem_extend := fun budA envA hAmb U v hvPos _ _ _ => by
        have hcF1 : envKissat1.constants vNameFalse = some ⟨0, .sort .zero⟩ := by
          rw [envKissat1_const_eq, ite_eq_right hneRF.symm, ite_eq_left rfl]
        have hcR1 : envKissat1.constants vNameFalse.mkRec = some ⟨1, falseRecTyK⟩ := by
          rw [envKissat1_const_eq, ite_eq_left rfl]
        have hcFA : envA.constants vNameFalse = some ⟨0, .sort .zero⟩ := hAmb.env_le.1 _ _ hcF1
        have hcRA : envA.constants vNameFalse.mkRec = some ⟨1, falseRecTyK⟩ :=
          hAmb.env_le.1 _ _ hcR1
        have hokFA : budA.okConst vNameFalse [] := (hAmb.const_iff _ _ [] hcF1).mpr hBudF
        let M' : VName → List VLevel → boundedHierarchy8.Val := fun c ls =>
          if c = vNameFalse then
            match ls with
            | [] => gFalseType boundedHierarchy8 budA envA U v
            | _ => boundedHierarchy8.empty
          else if c = vNameFalse.mkRec then
            match canonLevels U ls with
            | [l] => gFalseRecVal boundedHierarchy8 budA envA U v l
            | _ => boundedHierarchy8.empty
          else boundedHierarchy8.empty
        refine ⟨M', (fun _ _ hc _ => by cases hc), ?_, ?_,
          (fun {_ _} hd _ _ _ => by rw [hNoDefEqs] at hd; cases hd), ?_, ?_⟩
        · intro c ls1 ls2 hw1 _ heq
          by_cases h1 : c = vNameFalse
          · subst h1
            have hLen : ls1.length = ls2.length := vLevel_listEquiv_length heq
            cases ls1 with
            | nil => cases ls2 with | nil => rfl | cons _ _ => simp at hLen
            | cons _ _ => cases ls2 with | nil => simp at hLen | cons _ _ => simp [M']
          · by_cases h2 : c = vNameFalse.mkRec
            · subst h2; simp only [M', h1, ↓reduceIte, canonLevels_eq_wf hw1 heq]
            · simp only [M', h1, h2, ↓reduceIte]
        · intro c ci ls _ hc hlen hwf hokA
          change envKissat1.constants c = some ci at hc; rw [envKissat1_const_eq] at hc
          by_cases h1 : c = vNameFalse.mkRec
          · subst h1; rw [ite_eq_left rfl] at hc; injection hc with hci; subst hci
            cases ls with
            | nil => simp at hlen
            | cons l tl =>
              cases tl with
              | cons _ _ => simp at hlen
              | nil =>
                have hwl : l.WF U := hwf l List.mem_cons_self
                have hokR1 : budKissat1.okConst vNameFalse.mkRec [l.eval v] :=
                  (hAmb.const_iff _ _ [l.eval v] hcR1).mp (by simpa using hokA)
                have h7 : l.eval v ≤ 7 := hBudRec7 (l.eval v) hokR1
                have hBs : InBound8 (l.eval v + 1) := by change l.eval v + 1 ≤ 8; omega
                obtain ⟨hCLen, hCWf, hCEq⟩ := canonLevels_spec hwf
                cases hCan : canonLevels U [l] with
                | nil => rw [hCan] at hCLen; simp at hCLen
                | cons lC tlC =>
                  cases tlC with
                  | cons _ _ => rw [hCan] at hCLen; simp at hCLen
                  | nil =>
                    rw [hCan] at hCWf hCEq
                    have hwlC : lC.WF U := hCWf lC List.mem_cons_self
                    have heqC : l.Equiv lC := by cases hCEq with | cons h _ => exact h
                    have hMR : M' vNameFalse.mkRec [l] =
                        gFalseRecVal boundedHierarchy8 budA envA U v l := by
                      simp only [M', hneRF, ↓reduceIte, hCan]
                      exact (gFalseRecVal_congr boundedHierarchy8 budA envA U v hAmb.envA_closed
                        (fun i hi => hvPos i hi) hcFA hcRA hokFA hwl hwlC heqC hBs
                        (by simpa using hokA)).symm
                    exact gFalseRec_const_ok boundedHierarchy8 budA envA U v hAmb.envA_closed
                      (fun i hi => hvPos i hi) hcFA hcRA hokFA
                      (by simp [M']) hwl hBs (by simpa using hokA) hMR
          · rw [ite_eq_right h1] at hc
            by_cases h2 : c = vNameFalse
            · subst h2; rw [ite_eq_left rfl] at hc; injection hc with hci; subst hci
              cases ls with
              | cons _ _ => simp at hlen
              | nil =>
                exact gFalse_const_ok boundedHierarchy8 budA envA U v hAmb.envA_closed
                  (fun i hi => hvPos i hi) hcFA hokFA (by simp [M'])
            · rw [ite_eq_right h2] at hc; cases hc
        · intro decl' d hd ls argVals w _ hc _ _ hmem
          change envKissat1.constants _ = _ at hc; rw [envKissat1_const_eq] at hc
          split at hc
          · injection hc with hci; exact False.elim (hNotIndRec decl' d hd (VConstant.mk.inj hci).2)
          · split at hc
            · rename_i hNm; rw [hNm] at hmem; simp only [M', ↓reduceIte] at hmem
              cases ls with
              | cons _ _ =>
                rw [gApps_empty] at hmem
                exact False.elim (not_mem_empty_gSortCar boundedHierarchy8 _ _ _ _ _ hmem)
              | nil =>
                cases argVals with
                | cons _ _ =>
                  simp only [gApps_cons, gFalseType, gPropType, gApp_gType, gApps_empty] at hmem
                  exact False.elim (not_mem_empty_gSortCar boundedHierarchy8 _ _ _ _ _ hmem)
                | nil =>
                  rw [hNm]; simp only [M', ↓reduceIte, gApps_nil]
                  unfold gFalseType gPropType; dsimp only
                  rw [gTag_gType, boundedHierarchy8.fst_pair]
                  exact ⟨fun h => absurd (boundedHierarchy8.natVal_inj h) (by decide),
                         fun h => absurd (boundedHierarchy8.natVal_inj h) (by decide)⟩
            · cases hc
        · intro decl' d hd us1 us2 args1 args2 w1 w2 _ hc _ _ _ _ _ _ hm1 hm2 ha1 ha2 _
          change envKissat1.constants _ = _ at hc; rw [envKissat1_const_eq] at hc
          split at hc
          · injection hc with hci; exact False.elim (hNotIndRec decl' d hd (VConstant.mk.inj hci).2)
          · split at hc
            · rename_i hNm; injection hc with hci
              have hTeleNil : decl'.params ++ (decl'.types[d]'hd).indices = [] := by
                have hT := (VConstant.mk.inj hci).2; dsimp only [VInductDecl.indTypeExpr] at hT
                cases hL : decl'.params ++ (decl'.types[d]'hd).indices with
                | nil => rfl | cons _ _ => rw [hL] at hT; simp [VExpr.foralls] at hT
              have hLen0 : decl'.numParams + (decl'.types[d]'hd).indices.length = 0 := by
                have := congrArg List.length hTeleNil; simpa [VInductDecl.numParams] using this
              rw [hLen0] at ha1 ha2; rw [hNm] at hm1 hm2; simp only [M', ↓reduceIte] at hm1 hm2
              cases us1 with
              | cons _ _ =>
                rw [gApps_empty] at hm1
                exact False.elim (not_mem_empty_gSortCar boundedHierarchy8 _ _ _ _ _ hm1)
              | nil =>
                cases us2 with
                | cons _ _ =>
                  rw [gApps_empty] at hm2
                  exact False.elim (not_mem_empty_gSortCar boundedHierarchy8 _ _ _ _ _ hm2)
                | nil => exact ⟨.nil, fun _ hk1 _ => by omega⟩
            · cases hc }

/-- **`0`-Hyp Non-Vacuous 1-Decl `[pDecl]` (`False`) Live Loop Witness
(`wit_univTc7_live_loop_false_zero_hyp`):**
upgrades `wit_castB7_live_loop_false_prefixGuided`'s strictly-positive (`rc = 0#32`, ZERO
`False.elim`s!) 1-decl `[pDecl]` (`[witFalseIndDecl]`) step spec `S_step` to
`witUnivTc7FalsePrefixInv` (carrying FULL `sfUnivTc7ExtraInv` = `SfMetaIndState7 ∧ GEnvIndState
boundedHierarchy8` via `wit_univTc7_false_gEnvIndState_zero_hyp`), delivering live
`lkSfDeclLoopSpec` execution on mapped finite `Mem 64` `m0` with `SfStreamSoundCastB7Ext
sfUnivTc7ExtraInv` AND `SfStreamSoundCastB8`! -/
theorem wit_univTc7_live_loop_false_zero_hyp :
    ∃ (m0 : Mem 64) (pDecl : BitVec 64)
      (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SpecMono S_step ∧
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witUnivTc7FalsePrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧ SfStreamSoundCastB7Ext (witUnivTc7FalsePrefixInv 1) ∧
          SfStreamSoundCastB7Ext sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8) := by
  obtain ⟨m0, pDecl, S_step, hMono, hStepK, hLoopK⟩ := wit_castB7_live_loop_false_prefixGuided
  have hStepU : SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl]
      witUnivTc7FalsePrefixInv (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
      witRt 0#64 0#64 witEnv witSt 0#64 := by
    intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hLt hDrop hAt hInv hSup hPol hLive
      hKm hMem hPre
    have hIdx0 : idx = 0 := by simp at hLt; omega
    subst hIdx0
    have hInvK : SfDeclLoopInvExt (witKissat0PrefixInv 0) witRt witEnv budSub bud oc lkenv env H
        m :=
      ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
       hInv.2.2.2.2.2.2.1.1, hInv.2.2.2.2.2.2.2⟩
    have hRes := hStepK 0 p ps d ds budSub bud oc lkenv env H F_used m Q hLt hDrop hAt hInvK hSup
      hPol hLive hKm hMem hPre
    refine hMono _ _ _ _ _ _ hRes fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
    obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hKm', hLe', hOut', hLive', hMem'⟩ :=
      hok hrc
    obtain ⟨hMeta', rfl, rfl, rfl, rfl, rfl⟩ := hInv'.2.2.2.2.2.2
    have hEx' : sfUnivTc7ExtraInv budKissat1 budKissat1 (fun _ _ _ _ _ _ => False) lkEnvFalseW
        envKissat1 := ⟨hMeta', wit_univTc7_false_gEnvIndState_zero_hyp⟩
    exact ⟨budKissat1, budKissat1, (fun _ _ _ _ _ _ => False), lkEnvFalseW, envKissat1, H', F',
      ⟨hInv'.1, hInv'.2.1, hInv'.2.2.1, hInv'.2.2.2.1, hInv'.2.2.2.2.1, hInv'.2.2.2.2.2.1,
       hEx', rfl, rfl, rfl, rfl, rfl⟩, hKm', hLe', hOut', hLive', hMem'⟩
  have hLoopU : lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
      (fun (rc, ()) _ =>
        rc = 0#32 ∧ SfStreamSoundCastB7Ext (witUnivTc7FalsePrefixInv 1) ∧
        SfStreamSoundCastB7Ext sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8) := by
    refine lkSfDeclLoopSpec_mono hMono hLoopK fun ⟨rc, ⟨⟩⟩ _ ⟨hrc0, hStrK, hStr8⟩ => ?_
    obtain ⟨budSub', bud', oc', lkenv', env', hwf', htr', hal', hle', hExK', hCons'⟩ := hStrK
    obtain ⟨hMeta', rfl, rfl, rfl, rfl, rfl⟩ := hExK'
    have hEx' : sfUnivTc7ExtraInv budKissat1 budKissat1 (fun _ _ _ _ _ _ => False) lkEnvFalseW
        envKissat1 := ⟨hMeta', wit_univTc7_false_gEnvIndState_zero_hyp⟩
    exact ⟨hrc0,
      ⟨budKissat1, budKissat1, (fun _ _ _ _ _ _ => False), lkEnvFalseW, envKissat1,
        hwf', htr', hal', hle', ⟨hEx', rfl, rfl, rfl, rfl, rfl⟩, hCons'⟩,
      ⟨budKissat1, budKissat1, (fun _ _ _ _ _ _ => False), lkEnvFalseW, envKissat1,
        hwf', htr', hal', hle', hEx', hCons'⟩,
      hStr8⟩
  exact ⟨m0, pDecl, S_step, hMono, hStepU, hLoopU⟩

/-! ## 3. Headline `0`-Hyp (`isForall = false`) Concrete `Mem 64` Coexistence Capstone -/

/-- **Headline `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) Concrete `Mem 64`
Witness (`nv_univTc7StepLeaf_zero_hyp`, `<= std3`):**
simultaneously verifies on real mapped finite `Mem 64`:
1. `wit_univTc7_empty_heap_zero_hyp` (live mapped `Mem 64` `m0` carrying `SfDeclLoopInvExt
   sfUnivTc7ExtraInv` + `SfDeclLoopInvCastB7 sfUnivGEnvIndInv7` + `CrMetaBaseWfB`),
2. `wit_univTc7_step_myId_zero_hyp` (live `sfUnivTc7_step_defn` advancing `SfMetaIndState7`,
   `GEnvIndState boundedHierarchy8`, `DeclAddOutcomeCastB7`, and `CrMetaBaseWfB` on `myId.{u}`),
3. `wit_univTc7_live_loop_false_zero_hyp` (non-vacuous 1-decl `[pDecl]` / `[witFalseIndDecl]`
   `SfLoopStepSoundPrefixGuided` + `lkSfDeclLoopSpec` execution on mapped `Mem 64` `m0` yielding
   `rc = 0#32 ∧ SfStreamSoundCastB7Ext (witUnivTc7FalsePrefixInv 1) ∧ SfStreamSoundCastB7Ext
   sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8`),
4. Unconditional `std3Ax_ne_quot_and_notIndTy` on ALL 3 canonical `std3` axioms (`propext`,
   `Quot.sound`, `Classical.choice`). -/
theorem nv_univTc7StepLeaf_zero_hyp :
    (∃ (m0 : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64) (F0 : Mem 64 → Prop),
      LiveDeclIn H0 pDecl witFalseIndDecl ∧
      (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 witEnv {} ⋆
        SfDeclsArrayMem witSt 0 [pDecl] ⋆ F0) m0 ∧
      SfDeclLoopInvExt sfUnivTc7ExtraInv witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0) ∧
    (let okMyId : List Nat → Prop := fun us => us.length = 1 ∧ us.getD 0 0 ≤ 6
      let budSub' := budDefn8Sub VBudget.empty vNameMyId 1 vMyIdTy vMyIdVal okMyId
      let bud' := budDefn8 VBudget.empty vNameMyId 1 vMyIdTy vMyIdVal okMyId
      sfUnivTc7ExtraInv budSub' bud' (fun _ _ _ _ _ _ => False) lkenvMyIdOnly envMyIdOnly ∧
      (∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound8 bud' envMyIdOnly v)) ∧
    (∃ (m0 : Mem 64) (pDecl : BitVec 64)
      (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SpecMono S_step ∧
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witUnivTc7FalsePrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧ SfStreamSoundCastB7Ext (witUnivTc7FalsePrefixInv 1) ∧
          SfStreamSoundCastB7Ext sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8)) ∧
    (vNamePropext ≠ vNameQuot ∧ vNameQuotSound ≠ vNameQuot ∧ vNameClassicalChoice ≠ vNameQuot) := by
  obtain ⟨m0, H0, pDecl, F0, hDecl, _, hm0, hInv0, _, _⟩ := wit_univTc7_empty_heap_zero_hyp
  obtain ⟨_, hExMyId, hCrMyId⟩ := wit_univTc7_step_myId_zero_hyp
  have hP := (std3Ax_ne_quot_and_notIndTy (nm := vNamePropext) (uv := 0) (ty := vPropextType)
    (Or.inl ⟨rfl, rfl, rfl⟩)).1
  have hQ := (std3Ax_ne_quot_and_notIndTy (nm := vNameQuotSound) (uv := 1) (ty := vQuotSoundType)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).1
  have hC := (std3Ax_ne_quot_and_notIndTy (nm := vNameClassicalChoice) (uv := 1)
    (ty := vClassicalChoiceType) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))).1
  exact ⟨⟨m0, H0, pDecl, F0, hDecl, hm0, hInv0⟩, ⟨hExMyId, hCrMyId⟩,
    wit_univTc7_live_loop_false_zero_hyp, ⟨hP, hQ, hC⟩⟩

end

/-! ## 4. Compile-Time `isForall = false` & Direct `#assert_std3` Hygiene Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_univTc7_empty_heap_zero_hyp, ``wit_univTc7_step_myId_zero_hyp,
             ``wit_univTc7_false_gEnvIndState_zero_hyp, ``wit_univTc7_live_loop_false_zero_hyp,
             ``nv_univTc7StepLeaf_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 wit_univTc7_empty_heap_zero_hyp
#assert_std3 wit_univTc7_step_myId_zero_hyp
#assert_std3 witUnivTc7FalsePrefixInv
#assert_std3 wit_univTc7_false_gEnvIndState_zero_hyp
#assert_std3 wit_univTc7_live_loop_false_zero_hyp
#assert_std3 nv_univTc7StepLeaf_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafWitness
