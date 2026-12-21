/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage0
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage7
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Early Inductive Loops Semantics Top (`SingleFile/UnivIndLoopsSemEarlyTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
unified entry point assembling Stage 0 (`hMid` post-`mkIndFreshName` tail of `lk_ind_state_new`)
and Early Loop Stages `2` (`check_inductive_types`), `3` (`init_projs_eta`), and `7`
(`check_constructors`) with `MR 107` (`UnivIndStagesInner7Top`), `MR 108`
(`UnivIndStagesLoops7Top`), and sibling `MR 110`'s `sfIndLoopOkObligs8_of_early3_late5`:

1. **Stage-0 Pool/Env Pin Bridge**:
   - `sfIndStage0_pin_of_st0`: directly discharges `SfIndNonLoopStages6.st0_pin` from
     `SfIndEarlySt0` via `sfIndEarlyStage0Inv_pool_env`!
2. **Unified Early 3-Stage Loop Bundle (`SfIndEarlyLoopSem3`)**:
   - `SfIndEarlyLoopSem3`: packages `SfIndStage2LoopSem`, `SfIndStage3LoopSem`, and
     `SfIndStage7LoopSem` over a shared invariant family `StInv : Fin 14 → Mem 64 → Prop`.
   - `sfIndEarlyLoopSem3_to_ok3`: discharges the exact 3 early `LkIndLoopOkSpec` obligations
     (`ok2_checkTypes`, `ok3_initProjsEta`, `ok7_chkCtors`) matching sibling `MR 110`'s
     `sfIndLoopOkObligs8_of_early3_late5`!
   - `sfIndEarlyLoopSem3_to_stages3`: upgrades `SfIndEarlyLoopSem3` (with `CodeSpecMono (Ψ ro)`)
     into all 3 full `LkIndLoopStageSpec` contracts (`stage2`, `stage3`, `stage7`).
   - `sfIndLoopOkObligs8_of_earlySem3_late5`: combines `SfIndEarlyLoopSem3` with any 5 late
     `LkIndLoopOkSpec` obligations (`ok8`–`ok12`) directly into `MR 108`'s `SfIndLoopOkObligs8`.
3. **End-to-End `MR 107` / `MR 108` Assembly & Canonical 6-Shape ProjsEta Agreement**:
   - `sfIndCoreStagesInner7_of_earlySem_and_late5`: composes `sfIndStage0_stateNew_sem0_compiled`,
     `sfIndStage0_pin_of_st0`, `SfIndEarlyLoopSem3`, remaining non-loop stages, and 5 late loop
     `ok = true` contracts directly into `SfIndCoreStagesInner7`!
   - `lk_env_add_inductive_core_phase1_sound_castB7_of_earlySem`: lifts into `MR 108`'s full
     `Func.wpRoInd ... lk_env_add_inductive.body` (`WFStd3CastB7`, `AddDeclCastB7`,
     `DeclAddOutcomeCastB`, `InductWFB InBound7`, `RespectsStdHooks`).
   - `sfIndEarly_bsKissat6_projsEta_agree`: verifies `lkProjsEtaStepOk` across all 6 `bs_kissat`
     canonical inductive shapes (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`).
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage7
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Architecture-free import guard: zero ISA imports permitted.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemEarlyTop leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

private theorem cSpec_mono_et {Γ : Env} {nm : String} {as bs : List Ty} :
    SpecMono (Env.InductiveWp5.cSpec Γ nm as bs) := by
  intro xs m Q1 Q2 X1 X2 ⟨Q0, h0, hq0⟩ hq
  exact ⟨Q0, h0, fun r m' h' => hq r m' (hq0 r m' h')⟩

public section

/-! ## 1. Stage-0 Pool/Env Pin Bridge -/

/-- Discharges `SfIndNonLoopStages6.st0_pin` directly from `SfIndEarlySt0` via
`sfIndEarlyStage0Inv_pool_env`! -/
theorem sfIndStage0_pin_of_st0 {den : LkHeapDen} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {m0 : Mem 64}
    (hSt0 : SfIndEarlySt0 den lkenv rt pool envPtr opsPtr st lps np tys m0) :
    (∀ p R, (cell64 (st + 8#64) p ⋆ R) m0 → p = pool) ∧
    (∀ e R, (cell64 (st + 16#64) e ⋆ R) m0 → e = envPtr) :=
  sfIndEarlyStage0Inv_pool_env hSt0

/-! ## 2. Unified Early 3-Stage Loop Bundle (`Stages 2, 3, 7`) -/

/-- Unified semantic soundness bundle for all 3 early compiled loop stages (`2`: `checkTypes`,
`3`: `initProjsEta`, `7`: `chkCtors`) over a shared invariant family
`StInv : Fin 14 → Mem 64 → Prop`.
Retained fields: `sem2`, `sem3`, `sem7`, `st2_from_early`, `st2_to_early`, `st3_from_early`,
`st7_from_early`. -/
structure SfIndEarlyLoopSem3 (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr opsPtr st : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (StInv : Fin 14 → Mem 64 → Prop)
    (lpsP oldLvls indSz : BitVec 64)
    (Pframe2 : Mem 64 → Prop) (LoopI2 : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (Prest3 : SfIndEarlyStage2Snap → Mem 64 → Prop)
    (IndLoopI7 : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  sem2 : SfIndStage2LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd
    (StInv 1) lpsP oldLvls indSz Pframe2 LoopI2
  sem3 : SfIndStage3LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd Prest3
  sem7 : SfIndStage7LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd
    (StInv 6) indSz IndLoopI7
  st2_from_early : ∀ m, SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd m →
    StInv 2 m
  st2_to_early : ∀ m, StInv 2 m →
    SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd m
  st3_from_early : ∀ m, SfIndEarlySt3 den env lkenv rt pool envPtr opsPtr st lps np tys vd m →
    StInv 3 m
  st7_from_early : ∀ m, SfIndEarlySt7 den env lkenv rt pool envPtr opsPtr st lps np tys vd m →
    StInv 7 m

/-- Discharges all 3 early `LkIndLoopOkSpec` obligations (`ok2`, `ok3`, `ok7`) from
`SfIndEarlyLoopSem3`, matching sibling `MR 110`'s `sfIndLoopOkObligs8_of_early3_late5`! -/
theorem sfIndEarlyLoopSem3_to_ok3 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {StInv : Fin 14 → Mem 64 → Prop} {lpsP oldLvls indSz : BitVec 64}
    {Pframe2 : Mem 64 → Prop} {LoopI2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {Prest3 : SfIndEarlyStage2Snap → Mem 64 → Prop}
    {IndLoopI7 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hEarly : SfIndEarlyLoopSem3 Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd
      StInv lpsP oldLvls indSz Pframe2 LoopI2 Prest3 IndLoopI7) :
    LkIndLoopOkSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt st (StInv 1) (StInv 2) ∧
    LkIndLoopOkSpec
      (lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB))
      rt st (StInv 2) (StInv 3) ∧
    LkIndLoopOkSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt st (StInv 6) (StInv 7) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m Q h1 hSpec
    exact sfIndStage2_checkTypes_mono (sfIndStage2_checkTypes_ok_sem hEarly.sem2 h1 hSpec)
      fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq, hst2⟩ => ⟨hq, fun ht => hEarly.st2_from_early m' (hst2 ht)⟩
  · intro m Q h2 hSpec
    exact sfIndStage3_initProjsEta_mono cSpec_mono_et
      (sfIndStage3_initProjsEta_ok_sem hEarly.sem3 (hEarly.st2_to_early m h2) hSpec)
      (fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq, hst3⟩ => ⟨hq, fun ht => hEarly.st3_from_early m' (hst3 ht)⟩)
  · intro m Q h6 hSpec
    exact sfIndStage7_chkCtors_mono
      (fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq, hst7⟩ => ⟨hq, fun ht => hEarly.st7_from_early m' (hst7 ht)⟩)
      (sfIndStage7_chkCtors_ok_sem hEarly.sem7 h6 hSpec)

/-- Upgrades `SfIndEarlyLoopSem3` (with `CodeSpecMono (Ψ ro)`) into all 3 full compiled
`LkIndLoopStageSpec` contracts (`stage2_checkTypes`, `stage3_initProjsEta`, `stage7_chkCtors`)! -/
theorem sfIndEarlyLoopSem3_to_stages3 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro))
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {StInv : Fin 14 → Mem 64 → Prop} {lpsP oldLvls indSz : BitVec 64}
    {Pframe2 : Mem 64 → Prop} {LoopI2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {Prest3 : SfIndEarlyStage2Snap → Mem 64 → Prop}
    {IndLoopI7 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hEarly : SfIndEarlyLoopSem3 Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd
      StInv lpsP oldLvls indSz Pframe2 LoopI2 Prest3 IndLoopI7) :
    LkIndLoopStageSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt st (StInv 1) (StInv 2) ∧
    LkIndLoopStageSpec
      (lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB))
      rt st (StInv 2) (StInv 3) ∧
    LkIndLoopStageSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt st (StInv 6) (StInv 7) := by
  obtain ⟨h2, h3, h7⟩ := sfIndEarlyLoopSem3_to_ok3 hEarly
  exact ⟨sfIndStage2_checkTypes_compiled hΨm h2, sfIndStage3_initProjsEta_compiled h3,
    sfIndStage7_chkCtors_compiled hΨm h7⟩

/-- Combines our 3 early semantic loop witnesses (`SfIndEarlyLoopSem3`) with any 5 late
`LkIndLoopOkSpec` obligations (`ok8`–`ok12`, e.g. from sibling `MR 110`'s
`sfIndLateLoopSem5_to_ok5`) directly into `MR 108`'s `SfIndLoopOkObligs8`! -/
theorem sfIndLoopOkObligs8_of_earlySem3_late5 {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {StInv : Fin 14 → Mem 64 → Prop} {lpsP oldLvls indSz : BitVec 64}
    {Pframe2 : Mem 64 → Prop} {LoopI2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {Prest3 : SfIndEarlyStage2Snap → Mem 64 → Prop}
    {IndLoopI7 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hEarly : SfIndEarlyLoopSem3 Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd
      StInv lpsP oldLvls indSz Pframe2 LoopI2 Prest3 IndLoopI7)
    (hOk8 : LkIndLoopOkSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt st (StInv 7) (StInv 8))
    (hOk9 : LkIndLoopOkSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt st (StInv 8) (StInv 9))
    (hOk10 : LkIndLoopOkSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt st (StInv 9) (StInv 10))
    (hOk11 : LkIndLoopOkSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt st (StInv 10) (StInv 11))
    (hOk12 : LkIndLoopOkSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt st (StInv 11) (StInv 12)) :
    SfIndLoopOkObligs8 Γext Ψ ro rt st StInv := by
  obtain ⟨h2, h3, h7⟩ := sfIndEarlyLoopSem3_to_ok3 hEarly
  exact ⟨h2, h3, h7, hOk8, hOk9, hOk10, hOk11, hOk12⟩

/-! ## 3. End-to-End `MR 107` / `MR 108` Assembly & Canonical 6-Shape Agreement -/

/-- Remaining non-loop stage obligations (`1`, `4`, `5`, `6`, `13`, `st13_facts`) with Stage-0
`st0_pin` AUTOMATICALLY discharged from `SfIndEarlySt0` via `sfIndStage0_pin_of_st0`.
Retained fields: `st0_to_early`, `stage1_upgrade`, `stage4_kTarget`, `stage5_largeElim`,
`stage6_elimLevel`, `stage13_cleanCommit`, `st13_facts`. -/
structure SfIndRestNonLoop5 (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (stWrap decl' st : BitVec 64) (StInv : Fin 14 → Mem 64 → Prop) : Prop where
  st0_to_early : ∀ m0, StInv 0 m0 →
    SfIndEarlySt0 den lkenv rt pool envPtr opsPtr st lps np tys m0
  stage1_upgrade : ∀ {m0 lpsP}, StInv 0 m0 → (∃ R, (cell64 (st + 72#64) lpsP ⋆ R) m0) →
    (∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
      LkNatPairCompat NatAt m0 ∧ LkNameMemDet NatAt m0 ∧
      lkNameListMemAt NatAt m0 nms lpsP ∧ nms.Nodup) →
    StInv 1 m0
  stage4_kTarget : ∀ {m3 Q3}, StInv 3 m3 →
    lkIndInitKTargetSpec (st, ()) m3 Q3 (fun _ _ _ _ => False) →
    lkIndInitKTargetSpec (st, ()) m3
      (fun (rc, ()) m4 => Q3 (rc, ()) m4 ∧ (rc = 0#32 → StInv 4 m4)) (fun _ _ _ _ => False)
  stage5_largeElim : ∀ {m4 Q4}, StInv 4 m4 →
    lkIndCheckLargeElimSpec (st, ()) m4 Q4 (fun _ _ _ _ => False) →
    lkIndCheckLargeElimSpec (st, ()) m4
      (fun (rc, ()) m5 => Q4 (rc, ()) m5 ∧ (rc = 0#32 → StInv 5 m5)) (fun _ _ _ _ => False)
  stage6_elimLevel : ∀ {m5 Q5}, StInv 5 m5 →
    lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
      (st, ()) m5 Q5 (fun _ _ _ _ => False) →
    lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
      (st, ()) m5
      (fun (rc, ()) m6 => Q5 (rc, ()) m6 ∧ (rc = 0#32 → StInv 6 m6)) (fun _ _ _ _ => False)
  stage13_cleanCommit : ∀ {m12 pool2 env2 addD addSz Q12}, StInv 12 m12 →
    (∃ R, (cell64 (st + 8#64) pool2 ⋆ R) m12) →
    (∃ R, (cell64 (st + 16#64) env2 ⋆ R) m12) →
    (∃ R, (cell64 (st + 240#64) addD ⋆ R) m12) →
    (∃ R, (cell64 (st + 248#64) addSz ⋆ R) m12) →
    Γext "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12 Q12 (fun _ _ _ _ => False) →
    Γext "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12
      (fun r m13 => Q12 r m13 ∧ StInv 13 m13) (fun _ _ _ _ => False)
  st13_facts : ∀ {m13}, StInv 13 m13 →
    SfIndStateOwned den CorePres rt envPtr st m13 ∧
    ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
      den.denEnv m13 envPtr lkenv' ∧ CorePres stWrap decl' m13 ∧
      LkIndPhase1RunFacts InBound7 budSub lkenv lkenv' env lps np tys vd okInd ∧
      (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
        vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC)

/-- **Unified `SfIndCoreStagesInner7` Assembly (`sfIndCoreStagesInner7_of_earlySem_and_late5`)**:
composes Stage 0 (`sfIndStage0_stateNew_sem0_compiled` discharging `MR 107`'s `hMid` into
`SfIndEarlySt0` + automatic `sfIndStage0_pin_of_st0`), Early Loop Stages `2, 3, 7`
(`SfIndEarlyLoopSem3`), remaining non-loop stages (`SfIndRestNonLoop5`), and 5 late loop
`ok = true` contracts (`ok8`–`ok12`) directly into `MR 107`'s `SfIndCoreStagesInner7`! -/
theorem sfIndCoreStagesInner7_of_earlySem_and_late5 {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {den : LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hStage0Pre : ∀ {stWrap decl' : BitVec 64} {m : Mem 64},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      ∃ (H : LkHeapMap) (OpsEnv : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
        (LkLiveHeapExtCore rt H ⋆ OpsEnv) m ∧ SfScratchOwned (sfScratchOwn rt) kept m ∧
        ((¬ ∃ R, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m) →
          ∀ (st lpsP npRaw pfx : BitVec 64) (_isU _saf : BitVec 32) (m2 : Mem 64),
          st ≠ 0#64 → pfx ≠ 0#64 →
          (∃ R, (sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) m2) →
          ∃ (itPtrs : List (BitVec 64)) (Pextra : Mem 64 → Prop)
            (regs : List RegionEntry) (live : AllocMap),
            itPtrs.length = tys.length ∧ itPtrs.length * 8 < 2 ^ 64 ∧ (lkUnbox npRaw).toNat = np ∧
            (let Pbase : Mem 64 → Prop :=
              sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
              cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆
              cell64 (st + 280#64) 0#64 ⋆ Pextra
             (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
               lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2 ∧
             (∀ K, (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
                 lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2 →
               lkNgenInitSpec (st + 32#64, pfx, ()) m2 K (fun _ _ _ _ => False) →
               lkNgenInitSpec (st + 32#64, pfx, ()) m2
                 (fun r m3 => K r m3 ∧
                   (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                     lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3)
                 (fun _ _ _ _ => False)) ∧
             (∀ m3 K,
               (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                 lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3 →
               lkDecCoreSpec (rt, pfx, ()) m3 K (fun _ _ _ _ => False) →
               lkDecCoreSpec (rt, pfx, ()) m3
                 (fun r m4 => K r m4 ∧ ∃ regs4 live4,
                   (MultiHeapInv rt regs4 live4 ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                     lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m4)
                 (fun _ _ _ _ => False)) ∧
             (∀ m4 ts0, (∃ R, (Pextra ⋆ R) m4) → (∃ R, (cell64 (decl' + 24#64) ts0 ⋆ R) m4) →
               LkIndTypeListAt m4 ts0 itPtrs) ∧
             (∀ ts xs m0 m1, (∃ R, (Pextra ⋆ R) m0) → (∃ R, (Pextra ⋆ R) m1) →
               LkIndTypeListAt m0 ts xs → LkIndTypeListAt m1 ts xs) ∧
             (∀ hd data sz cap acc rg lv m0 Kinc,
               (let Pcore : Mem 64 → Prop :=
                 sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
                 lkNameGenMem (st + 32#64) pfx 0#64 ⋆ cell64 (st + 144#64) 0#64 ⋆
                 cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
                (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m0 →
                lkIncSpec (hd, ()) m0 Kinc (fun _ _ _ _ => False) →
                lkIncSpec (hd, ()) m0 (fun r m1 => Kinc r m1 ∧
                  (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m1)
                  (fun _ _ _ _ => False))) ∧
             (∀ m', (∃ R, (Pextra ⋆ R) m') → den.denEnv m' envPtr lkenv ∧ den.denLps m' lpsP lps))))
    (hAfterSt0 : ∀ {stWrap decl' st : BitVec 64} {m0 : Mem 64},
      st ≠ 0#64 → SfIndEarlySt0 den lkenv rt pool envPtr opsPtr st lps np tys m0 →
      ∃ (StInv : Fin 14 → Mem 64 → Prop) (vd : VInductDecl) (lpsP oldLvls indSz : BitVec 64)
        (Pframe2 : Mem 64 → Prop) (LoopI2 : BitVec 64 → BitVec 64 → Mem 64 → Prop)
        (Prest3 : SfIndEarlyStage2Snap → Mem 64 → Prop)
        (IndLoopI7 : BitVec 64 → BitVec 64 → Mem 64 → Prop),
        StInv 0 m0 ∧
        SfIndRestNonLoop5 budSub Γext Ψ ro den CorePres env lkenv rt pool envPtr opsPtr
          lps np tys stWrap decl' st StInv ∧
        SfIndEarlyLoopSem3 Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd
          StInv lpsP oldLvls indSz Pframe2 LoopI2 Prest3 IndLoopI7 ∧
        LkIndLoopOkSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
          rt st (StInv 7) (StInv 8) ∧
        LkIndLoopOkSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
          rt st (StInv 8) (StInv 9) ∧
        LkIndLoopOkSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
          rt st (StInv 9) (StInv 10) ∧
        LkIndLoopOkSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
          rt st (StInv 10) (StInv 11) ∧
        LkIndLoopOkSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
          rt st (StInv 11) (StInv 12)) :
    SfIndCoreStagesInner7 budSub Γext Ψ ro den DenIndDecl CorePres env lkenv rt pool envPtr opsPtr
      lps np tys := by
  refine sfIndCoreStagesInner7_of_loops8 hΨm ?_
  intro stWrap decl' m Q hDen hDecl hCp hSn
  obtain ⟨H, OpsEnv, kept, hCore, hOwn, hPostMk⟩ := hStage0Pre hDen hDecl hCp
  have hSt0 := sfIndStage0_stateNew_sem0_compiled hCore hOwn hPostMk hSn
  refine lkIndStateNewSpec_mono hSt0 fun ⟨st, ⟨⟩⟩ m' ⟨hq, hnn⟩ => ⟨hq, fun hst => ?_⟩
  obtain ⟨StInv, vd, lpsP, oldLvls, indSz, Pframe2, LoopI2, Prest3, IndLoopI7,
    hInv0, hRest, hEarly, hOk8, hOk9, hOk10, hOk11, hOk12⟩ := hAfterSt0 hst (hnn hst)
  refine ⟨StInv, hInv0, ?_,
    sfIndLoopOkObligs8_of_earlySem3_late5 hEarly hOk8 hOk9 hOk10 hOk11 hOk12⟩
  exact
    { st0_pin := fun h0 => sfIndStage0_pin_of_st0 (hRest.st0_to_early _ h0)
    , stage1_upgrade := hRest.stage1_upgrade
    , stage4_kTarget := hRest.stage4_kTarget
    , stage5_largeElim := hRest.stage5_largeElim
    , stage6_elimLevel := hRest.stage6_elimLevel
    , stage13_cleanCommit := hRest.stage13_cleanCommit
    , st13_facts := hRest.st13_facts }

/-- **Top-Level Phase-1 Soundness Assembly**
(`lk_env_add_inductive_core_phase1_sound_castB7_of_earlySem`):
connects Stage 0 (`hMid` → `SfIndEarlySt0` + automatic `st0_pin`), Early Loop Stages `2, 3, 7`
(`SfIndEarlyLoopSem3`), remaining non-loop stages, and 5 late loop `ok = true` contracts into
`Func.wpRoInd ... lk_env_add_inductive.body` (`WFStd3CastB7`, `AddDeclCastB7`,
`DeclAddOutcomeCastB`, `InductWFB InBound7`, `RespectsStdHooks`)! -/
theorem lk_env_add_inductive_core_phase1_sound_castB7_of_earlySem
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hwf7 : WFStd3CastB7 budSub bud env oc)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hNested : SfNestedInner7 Γext Ψ ro den DenIndDecl rt pool envPtr declPtr opsPtr lkenv tys)
    (hStage0Pre : ∀ {stWrap decl' : BitVec 64} {m : Mem 64},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → SfOwnedIndDecl den rt envPtr stWrap decl' m →
      ∃ (H : LkHeapMap) (OpsEnv : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
        (LkLiveHeapExtCore rt H ⋆ OpsEnv) m ∧ SfScratchOwned (sfScratchOwn rt) kept m ∧
        ((¬ ∃ R, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m) →
          ∀ (st lpsP npRaw pfx : BitVec 64) (_isU _saf : BitVec 32) (m2 : Mem 64),
          st ≠ 0#64 → pfx ≠ 0#64 →
          (∃ R, (sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) m2) →
          ∃ (itPtrs : List (BitVec 64)) (Pextra : Mem 64 → Prop)
            (regs : List RegionEntry) (live : AllocMap),
            itPtrs.length = tys.length ∧ itPtrs.length * 8 < 2 ^ 64 ∧ (lkUnbox npRaw).toNat = np ∧
            (let Pbase : Mem 64 → Prop :=
              sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
              cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆
              cell64 (st + 280#64) 0#64 ⋆ Pextra
             (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
               lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2 ∧
             (∀ K, (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
                 lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2 →
               lkNgenInitSpec (st + 32#64, pfx, ()) m2 K (fun _ _ _ _ => False) →
               lkNgenInitSpec (st + 32#64, pfx, ()) m2
                 (fun r m3 => K r m3 ∧
                   (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                     lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3)
                 (fun _ _ _ _ => False)) ∧
             (∀ m3 K,
               (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                 lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3 →
               lkDecCoreSpec (rt, pfx, ()) m3 K (fun _ _ _ _ => False) →
               lkDecCoreSpec (rt, pfx, ()) m3
                 (fun r m4 => K r m4 ∧ ∃ regs4 live4,
                   (MultiHeapInv rt regs4 live4 ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                     lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m4)
                 (fun _ _ _ _ => False)) ∧
             (∀ m4 ts0, (∃ R, (Pextra ⋆ R) m4) → (∃ R, (cell64 (decl' + 24#64) ts0 ⋆ R) m4) →
               LkIndTypeListAt m4 ts0 itPtrs) ∧
             (∀ ts xs m0 m1, (∃ R, (Pextra ⋆ R) m0) → (∃ R, (Pextra ⋆ R) m1) →
               LkIndTypeListAt m0 ts xs → LkIndTypeListAt m1 ts xs) ∧
             (∀ hd data sz cap acc rg lv m0 Kinc,
               (let Pcore : Mem 64 → Prop :=
                 sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
                 lkNameGenMem (st + 32#64) pfx 0#64 ⋆ cell64 (st + 144#64) 0#64 ⋆
                 cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
                (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m0 →
                lkIncSpec (hd, ()) m0 Kinc (fun _ _ _ _ => False) →
                lkIncSpec (hd, ()) m0 (fun r m1 => Kinc r m1 ∧
                  (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m1)
                  (fun _ _ _ _ => False))) ∧
             (∀ m', (∃ R, (Pextra ⋆ R) m') → den.denEnv m' envPtr lkenv ∧ den.denLps m' lpsP lps))))
    (hAfterSt0 : ∀ {stWrap decl' st : BitVec 64} {m0 : Mem 64},
      st ≠ 0#64 → SfIndEarlySt0 den lkenv rt pool envPtr opsPtr st lps np tys m0 →
      ∃ (StInv : Fin 14 → Mem 64 → Prop) (vd : VInductDecl) (lpsP oldLvls indSz : BitVec 64)
        (Pframe2 : Mem 64 → Prop) (LoopI2 : BitVec 64 → BitVec 64 → Mem 64 → Prop)
        (Prest3 : SfIndEarlyStage2Snap → Mem 64 → Prop)
        (IndLoopI7 : BitVec 64 → BitVec 64 → Mem 64 → Prop),
        StInv 0 m0 ∧
        SfIndRestNonLoop5 budSub Γext Ψ ro den (SfOwnedIndDecl den rt envPtr) env lkenv rt pool
          envPtr opsPtr lps np tys stWrap decl' st StInv ∧
        SfIndEarlyLoopSem3 Γext Ψ ro den env lkenv rt pool envPtr opsPtr st lps np tys vd
          StInv lpsP oldLvls indSz Pframe2 LoopI2 Prest3 IndLoopI7 ∧
        LkIndLoopOkSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
          rt st (StInv 7) (StInv 8) ∧
        LkIndLoopOkSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
          rt st (StInv 8) (StInv 9) ∧
        LkIndLoopOkSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
          rt st (StInv 9) (StInv 10) ∧
        LkIndLoopOkSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
          rt st (StInv 10) (StInv 11) ∧
        LkIndLoopOkSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
          rt st (StInv 11) (StInv 12))
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      ty5 [i32] (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub7' := addInductBudget (InBound := InBound7) budSub vd okInd
            let bud7' := addInductBudget (InBound := InBound7) bud vd okInd
            let budSub8' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
            let bud8' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB InBound7 budSub env vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            AddDeclCastB7 budSub bud env oc (.induct vd) budSub7' bud7' (vd.addInduct env) ∧
            WFStd3CastB7 budSub7' bud7' (vd.addInduct env) oc' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys false)
              budSub8' bud8' lkenv' (vd.addInduct env) oc'))
      (fun _ _ _ _ => False) :=
  lk_env_add_inductive_core_phase1_sound_castB7_entry7 hΨm hcs hwf7 htr hal hNonNest hHook
    ⟨hNested, sfIndCoreStagesInner7_of_earlySem_and_late5 (hΨm ro) hStage0Pre hAfterSt0⟩
    hDen hDecl hPre

/-- All 6 canonical `bs_kissat` inductive shapes (`False`, `Nat`, `String`, `UInt64`, `ByteArray`,
`Eq`) satisfy `lkProjsEtaStepOk` on their exact Stage-3 metadata! -/
theorem sfIndEarly_bsKissat6_projsEta_agree :
    ∀ s ∈ bsKissatIndShape_all,
      let mt := bsKissatIndMeta s
      lkProjsEtaStepOk mt.hasProj mt.hasEta mt.numCtors mt.numIndices mt.isImpred mt.isRec =
        true := by
  intro s _
  exact bsKissatIndShape_projsEta_ok s

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndStage0_pin_of_st0
#assert_std3 SfIndEarlyLoopSem3
#assert_std3 sfIndEarlyLoopSem3_to_ok3
#assert_std3 sfIndEarlyLoopSem3_to_stages3
#assert_std3 sfIndLoopOkObligs8_of_earlySem3_late5
#assert_std3 SfIndRestNonLoop5
#assert_std3 sfIndCoreStagesInner7_of_earlySem_and_late5
#assert_std3 lk_env_add_inductive_core_phase1_sound_castB7_of_earlySem
#assert_std3 sfIndEarly_bsKissat6_projsEta_agree

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyTop
