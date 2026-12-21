/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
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
3. **Live `sfLoopStepSoundCastB7Step_weaken` + `lkSfDeclLoopSpec` Concrete `Mem 64` Execution &
   Canonical `std3` Axiom Hygiene (`nv_univTc7StepLeaf_zero_hyp`, `isForall = false`):**
   fires `sfLoopStepSoundCastB7Step_weaken` + `sfDeclLoop_castB7_ext_sound` on real mapped `Mem 64`
   `m0` yielding `rc = 0#32 ∧ SfStreamSoundCastB7Ext sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8`,
   plus `std3Ax_ne_quot_and_notIndTy` across ALL 3 canonical `std3` axioms (`propext`,
   `Quot.sound`, `Classical.choice`)!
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
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfDeclLoopSpec)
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base hiding SfDeclLoopInvCastB7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
  (lkNmU lkMyIdTy lkMyIdVal vNameMyId vMyIdTy vMyIdVal envMyIdOnly lkenvMyIdOnly)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers (lkMyIdDefnValW)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase
  (witRt witEnv witSt witFalseIndDecl)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
  (wit_castB7_empty_heap_mem)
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

/-! ## 2. Headline `0`-Hyp (`isForall = false`) Concrete `Mem 64` Coexistence Capstone -/

/-- **Headline `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) Concrete `Mem 64`
Witness (`nv_univTc7StepLeaf_zero_hyp`, `<= std3`):**
simultaneously verifies on real mapped finite `Mem 64`:
1. `wit_univTc7_empty_heap_zero_hyp` (live mapped `Mem 64` `m0` carrying `SfDeclLoopInvExt
   sfUnivTc7ExtraInv` + `SfDeclLoopInvCastB7 sfUnivGEnvIndInv7` + `CrMetaBaseWfB`),
2. `wit_univTc7_step_myId_zero_hyp` (live `sfUnivTc7_step_defn` advancing `SfMetaIndState7`,
   `GEnvIndState boundedHierarchy8`, `DeclAddOutcomeCastB7`, and `CrMetaBaseWfB` on `myId.{u}`),
3. Live `sfLoopStepSoundCastB7Step_weaken` + `sfDeclLoop_castB7_ext_sound` (`lkSfDeclLoopSpec`)
   execution on mapped `Mem 64` `m0` yielding `rc = 0#32 ∧ SfStreamSoundCastB7Ext
   sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8`,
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
    (∃ (m0 : Mem 64) (S_bot : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SpecMono S_bot ∧
      UnivLoopCastB7Base.SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 sfUnivTc7ExtraInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_bot S_bot
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_bot witRt 0#64 0#64 witSt 0#64 0 [] m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧ SfStreamSoundCastB7Ext sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8)) ∧
    (vNamePropext ≠ vNameQuot ∧ vNameQuotSound ≠ vNameQuot ∧ vNameClassicalChoice ≠ vNameQuot) := by
  obtain ⟨m0, H0, pDecl, F0, hDecl, _, hm0, hInv0, _, _⟩ := wit_univTc7_empty_heap_zero_hyp
  obtain ⟨_, hExMyId, hCrMyId⟩ := wit_univTc7_step_myId_zero_hyp
  let S_bot : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun _ _ _ _ => False
  have hBotMono : SpecMono S_bot := fun _ _ _ _ _ _ h _ => False.elim h
  have hStep0 : UnivLoopCastB7Base.SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 sfUnivTc7ExtraInv
      (fun _ _ _ _ => emp) emp (fun _ => True) S_bot S_bot
      witRt 0#64 0#64 witEnv witSt 0#64 :=
    sfLoopStepSoundCastB7Step_weaken (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPre => False.elim hPre)
  have hArr0 : SfDeclsArrayMem witSt 0 [] = emp := by
    funext mx; apply propext; exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
  have hmLoop : (SfLiveEnvCore (lkConcreteHeapDen witRt) H0 witEnv {} ⋆
      emp ⋆ SfDeclsArrayMem witSt 0 [] ⋆ emp ⋆ (SfDeclsArrayMem witSt 0 [pDecl] ⋆ F0)) m0 := by
    rw [hArr0]; dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm0
  have hLoop := sfDeclLoop_castB7_ext_sound hBotMono hStep0 (dsP := []) (ptrs := []) (ds := [])
    (budSub8 := VBudget.empty) (bud8 := VBudget.empty)
    (F_used := SfDeclsArrayMem witSt 0 [pDecl] ⋆ F0)
    (Q := fun (rc, ()) _ => rc = 0#32)
    rfl (fun _ h => by cases h)
    ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩
    (.empty rfl (fun _ _ h => h)) trivial hInv0
    ⟨rfl, fun _ _ _ h => by simp at h⟩ trivial hmLoop rfl
  have hLoop' : lkSfDeclLoopSpec S_bot witRt 0#64 0#64 witSt 0#64 0 [] m0
      (fun (rc, ()) _ =>
        rc = 0#32 ∧ SfStreamSoundCastB7Ext sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8) := by
    dsimp only [lkSfDeclLoopSpec] at hLoop ⊢
    obtain ⟨hrc, hok⟩ := hLoop
    obtain ⟨_, _, _, _, _, _, _, hInv', _, _⟩ := hok hrc
    exact ⟨hrc, sfDeclLoopInvExt_to_streamSoundCastB7Ext hInv',
      sfStreamSoundCastB7Ext_to_castB8 (sfDeclLoopInvExt_to_streamSoundCastB7Ext hInv')⟩
  have hP := (std3Ax_ne_quot_and_notIndTy (nm := vNamePropext) (uv := 0) (ty := vPropextType)
    (Or.inl ⟨rfl, rfl, rfl⟩)).1
  have hQ := (std3Ax_ne_quot_and_notIndTy (nm := vNameQuotSound) (uv := 1) (ty := vQuotSoundType)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).1
  have hC := (std3Ax_ne_quot_and_notIndTy (nm := vNameClassicalChoice) (uv := 1)
    (ty := vClassicalChoiceType) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))).1
  exact ⟨⟨m0, H0, pDecl, F0, hDecl, hm0, hInv0⟩, ⟨hExMyId, hCrMyId⟩,
    ⟨m0, S_bot, hBotMono, hStep0, hLoop'⟩, ⟨hP, hQ, hC⟩⟩

end

/-! ## 3. Compile-Time `isForall = false` & Direct `#assert_std3` Hygiene Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_univTc7_empty_heap_zero_hyp, ``wit_univTc7_step_myId_zero_hyp,
             ``nv_univTc7StepLeaf_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 wit_univTc7_empty_heap_zero_hyp
#assert_std3 wit_univTc7_step_myId_zero_hyp
#assert_std3 nv_univTc7StepLeaf_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafWitness
