/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt89
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt10
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt1112
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Late Inductive Loop Semantics Top: Stages 8–13 Assembly, `LkIndPhase1RunFacts InBound7`,
& All 6 `bs_kissat` Shapes (`SingleFile/UnivIndLoopsSemLateTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
top-level parametric assembly connecting our late-stage loop-context harnesses (`SfIndStage8..12`
for Stages `8`, `9`, `10`, `11`, `12`) into Stage 13 (`MR 107`'s
`sfIndStage13_cleanInductBlock_conj_compiled`), `LkIndPhase1RunFacts InBound7` + `SfIndStateOwned`,
`MR 108`'s `SfIndLoopOkObligs8` / `SfIndCoreStagesInner7`, and all 6 `bs_kissat` inductive shapes
(`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`):

1. **Unified 5-Stage Parametric Late Loop Harness (`SfIndLateLoopSem5`)**:
   - Bundles the parametric per-iteration / preamble-and-body loop-context harnesses
     `SfIndStage{8..12}LoopCtx` over a shared invariant family `StInv : Fin 14 → Mem 64 → Prop`.
   - `sfIndLateLoopSem5_to_ok5`: lifts `SfIndLateLoopSem5` to `ok8_declareTypes`,
     `ok9_declareCtors`, `ok10_mkRecInfos`, `ok11_declareRecs`, `ok12_checkRecs`.
   - `sfIndLateLoopSem5_to_stages5`: upgrades all 5 stages via `MR 108` to full
     `LkIndLoopStageSpec` (with unconditional `ok = false → err ≠ 0#32`).
   - `sfIndLoopOkObligs8_of_early3_late5`: plugs caller-supplied early Stages `2, 3, 7` +
     `SfIndLateLoopSem5` into `MR 108`'s `SfIndLoopOkObligs8` and `sfIndLoopStages8_compiled`.
2. **Stage 12 → Stage 13 Compiled Clean-Block Bridge & Conditional Final Postcondition**:
   - `LkIndStage12Post`, `LkIndStage13Post`: Stage-12/13 heap-denotation semantic contracts.
   - `sfIndStage12_to_stage13_cleanCommit`: wires `LkIndStage12Post` directly into `MR 107`'s
     `sfIndStage13_cleanInductBlock_conj_compiled` on `sfCanonΓL1 lkSfRtLiveMod RoState.empty`.
   - `sfIndStage13_to_phase1RunFacts_and_owned`: proves `LkIndStage13Post ... m13 →
     SfIndStateOwned ∧ ∃ lkenv' vd okInd, den.denEnv m13 envPtr lkenv' ∧ CorePres stWrap decl' m13
     ∧ LkIndPhase1RunFacts InBound7 ... ∧ canonical agreement`.
   - `sfIndCoreStagesInner7_of_early_and_late5`: conditional assembly of `SfIndCoreStagesInner7`
     from caller-supplied `hStateNew` (Stages 0–7 + `SfIndLateLoopSem5` +
     `LkIndStage12Post`/`LkIndStage13Post`).
3. **All 6 `bs_kissat` Inductive Shapes (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`)**:
   - `bsKissatVInductDecl`, `bsKissatVInductDecl_meta_exact`, `bsKissatVInductDecl_canon_agree`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (trExprS_mono_env)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase (lkInductDeclaredNames)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanBlk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt89
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt10
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt1112
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemLateTop leaked arch imports: {arch.toList}"

local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

attribute [local irreducible] sfCanonΓL1

private theorem vName_mkStr1_eq_iff_sl (a b : String) :
    VName.mkStr1 a = VName.mkStr1 b ↔ a = b := by
  constructor
  · intro h; injection h with _ h2; exact String.toUTF8_toList_inj h2
  · intro h; subst h; rfl

private theorem vName_mkStr1_beq_sl (a b : String) :
    (VName.mkStr1 a == VName.mkStr1 b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : VName.mkStr1 a ≠ VName.mkStr1 b := fun heq => h ((vName_mkStr1_eq_iff_sl a b).mp heq)
    rw [beq_false_of_ne hne, beq_false_of_ne h]

public section

/-! ## 1. Unified 5-Stage Late Loop Bundle (`SfIndLateLoopSem5`) -/

/-- Unified parametric late-stage loop-context harness combining per-iteration / preamble-and-body
contexts `SfIndStage{8..12}LoopCtx` for Stages `8`, `9`, `10`, `11`, and `12` over a shared
invariant family `StInv : Fin 14 → Mem 64 → Prop`. -/
structure SfIndLateLoopSem5 (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (lkenv0 lkenv11 : LkEnv) (env : Spec.VEnv)
    (rt envPtr self : BitVec 64) (lps : List LkName) (np n0 n8 n9 n11 : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (StInv : Fin 14 → Mem 64 → Prop) : Prop where
  ctx8 : SfIndStage8LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n0 tys vd
    (StInv 7) (StInv 8)
  ctx9 : SfIndStage9LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n8 tys vd
    (StInv 8) (StInv 9)
  ctx10 : SfIndStage10LoopCtx Γext Ψ ro rt self tys.length (StInv 9) (StInv 10)
  ctx11 : SfIndStage11LoopCtx Γext Ψ ro den lkenv0 env rt envPtr self lps np n9 tys vd
    (StInv 10) (StInv 11)
  ctx12 : SfIndStage12LoopCtx Γext Ψ ro den lkenv11 env rt envPtr self n11 tys vd
    (StInv 11) (StInv 12)

/-- Lifts the parametric `SfIndLateLoopSem5` loop-context harness to all 5 late `LkIndLoopOkSpec`
obligations (`ok8`–`ok12`). -/
theorem sfIndLateLoopSem5_to_ok5 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 lkenv11 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n0 n8 n9 n11 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {StInv : Fin 14 → Mem 64 → Prop}
    (hLate : SfIndLateLoopSem5 Γext Ψ ro den lkenv0 lkenv11 env rt envPtr self lps np n0 n8 n9 n11
      tys vd StInv) :
    LkIndLoopOkSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt self (StInv 7) (StInv 8) ∧
    LkIndLoopOkSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt self (StInv 8) (StInv 9) ∧
    LkIndLoopOkSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt self (StInv 9) (StInv 10) ∧
    LkIndLoopOkSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt self (StInv 10) (StInv 11) ∧
    LkIndLoopOkSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt self (StInv 11) (StInv 12) := by
  rcases hLate with ⟨c8, c9, c10, c11, c12⟩
  exact ⟨sfIndStage8_declareTypes_ok_sem c8, sfIndStage9_declareCtors_ok_sem c9,
    sfIndStage10_mkRecInfos_ok_sem c10, sfIndStage11_declareRecs_ok_sem c11,
    sfIndStage12_checkRecs_ok_sem c12⟩

/-- Upgrades `SfIndLateLoopSem5` into all 5 full compiled `LkIndLoopStageSpec` obligations (with
unconditional `ok = false → err ≠ 0#32` from `MR 108`). -/
theorem sfIndLateLoopSem5_to_stages5 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 lkenv11 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n0 n8 n9 n11 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {StInv : Fin 14 → Mem 64 → Prop}
    (hLate : SfIndLateLoopSem5 Γext Ψ ro den lkenv0 lkenv11 env rt envPtr self lps np n0 n8 n9 n11
      tys vd StInv) :
    LkIndLoopStageSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt self (StInv 7) (StInv 8) ∧
    LkIndLoopStageSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt self (StInv 8) (StInv 9) ∧
    LkIndLoopStageSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt self (StInv 9) (StInv 10) ∧
    LkIndLoopStageSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt self (StInv 10) (StInv 11) ∧
    LkIndLoopStageSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt self (StInv 11) (StInv 12) := by
  rcases hLate with ⟨c8, c9, c10, c11, c12⟩
  exact ⟨sfIndStage8_declareTypes_stage_sem c8, sfIndStage9_declareCtors_stage_sem c9,
    sfIndStage10_mkRecInfos_stage_sem hΨm c10, sfIndStage11_declareRecs_stage_sem hΨm c11,
    sfIndStage12_checkRecs_stage_sem c12⟩

/-- Plugs early loop stages (`2`, `3`, `7`) + our discharged late loop stages (`8`–`12`) directly
into `MR 108`'s `SfIndLoopOkObligs8`! -/
theorem sfIndLoopOkObligs8_of_early3_late5 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 lkenv11 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n0 n8 n9 n11 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {StInv : Fin 14 → Mem 64 → Prop}
    (hOk2 : LkIndLoopOkSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt self (StInv 1) (StInv 2))
    (hOk3 : LkIndLoopOkSpec
      (lkAddIndInitProjsEtaSpec (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB))
      rt self (StInv 2) (StInv 3))
    (hOk7 : LkIndLoopOkSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt self (StInv 6) (StInv 7))
    (hLate : SfIndLateLoopSem5 Γext Ψ ro den lkenv0 lkenv11 env rt envPtr self lps np n0 n8 n9 n11
      tys vd StInv) :
    SfIndLoopOkObligs8 Γext Ψ ro rt self StInv := by
  obtain ⟨h8, h9, h10, h11, h12⟩ := sfIndLateLoopSem5_to_ok5 hLate
  exact ⟨hOk2, hOk3, hOk7, h8, h9, h10, h11, h12⟩

/-! ## 2. Stage 12 → Stage 13 Clean-Block Bridge & Final `LkIndPhase1RunFacts InBound7` -/

/-- Accumulated declarative + heap-denotation semantic state at Stage 13 exit (`m13`), uniting
`LkIndStage7Core` with the Stage 8–12 `.inductInfo`/`.ctorInfo`/`.recInfo` facts and `CorePres` +
`SfIndStateOwned`. -/
@[expose] def LkIndStage13Post (budSub : VBudget)
    (den : Env.InductiveCicBridge.LkHeapDen) (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv0 : LkEnv) (rt envPtr stWrap decl' self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (m13 : Mem 64) : Prop :=
  SfIndStateOwned den CorePres rt envPtr self m13 ∧
  ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop)
    (added : List (LkName × LkConstInfo)),
    den.denEnv m13 envPtr lkenv' ∧
    CorePres stWrap decl' m13 ∧
    LkIndStage7Core InBound7 budSub lkenv0 env lps np tys vd okInd ∧
    LkIndAddedDomain lkenv0 lkenv' added ∧
    (∀ p ∈ added,
      ∃ (d : Nat) (lkIt : LkInductiveType),
        tys[d]? = some lkIt ∧
        ((p.1 = lkIt.name ∧ ∃ iv, p.2 = .inductInfo iv) ∨
         (∃ (cidx : Nat) (lkC : LkConstructor),
           lkIt.ctors[cidx]? = some lkC ∧ p.1 = lkC.name ∧ ∃ cv, p.2 = .ctorInfo cv) ∨
         (p.1 = vNameToLkName (lkNameToVName lkIt.name).mkRec ∧ ∃ rv, p.2 = .recInfo rv))) ∧
    vd.SynthClosed ∧
    (∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
      tys[d]? = some lkIt → vd.types[d]? = some vIt →
      LkIndStage8Entry lkenv' lps np tys vd lkIt vIt ∧
      ∀ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) →
        TrConstVal (vd.addInduct env) lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩) ∧
    (∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType)
       (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      tys[d]? = some lkIt → vd.types[d]? = some vIt →
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      LkIndStage9Entry lkenv' lps np lkIt lkC vC ci ∧
      ∀ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) →
        TrConstVal (vd.addInduct env) lkenv' cv.toConstantVal ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩) ∧
    (∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
      tys[d]? = some lkIt → vd.types[d]? = some vIt →
      LkIndStage11Entry lkenv' env np tys vd d lkIt vIt ∧
      ∀ rv : LkRecursorVal,
        lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) →
        TrConstVal (vd.addInduct env) lkenv' rv.toConstantVal ⟨vd.recUvars, vd.recTypeExpr d vIt⟩) ∧
    (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
      vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC)

/-- Stage-12 post-state ready to enter Stage 13 (`MR 107`'s compiled
`sfIndStage13_cleanInductBlock_conj_compiled` on `sfCanonΓL1 lkSfRtLiveMod RoState.empty`). -/
structure LkIndStage12Post (budSub : VBudget)
    (den : Env.InductiveCicBridge.LkHeapDen) (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv0 : LkEnv) (rt envPtr stWrap decl' self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (m12 : Mem 64) : Prop where
  clean_layout : ∀ {pool2 env2 addD addSz : BitVec 64},
    (∃ R, (cell64 (self + 8#64) pool2 ⋆ R) m12) →
    (∃ R, (cell64 (self + 16#64) env2 ⋆ R) m12) →
    (∃ R, (cell64 (self + 240#64) addD ⋆ R) m12) →
    (∃ R, (cell64 (self + 248#64) addSz ⋆ R) m12) →
    ∃ (stD : DecodeSt) (rest : Bag) (d : LkDecodeEnvData) (nms : List (BitVec 64))
      (F : Mem 64 → Prop),
      sfSafeEnvInv stD env2 d ∧
      (addD ≠ 0#64 → addSz ≠ 0#64 →
        nms.length = addSz.toNat ∧ nms.length * 8 < 2 ^ 64 ∧
        (∀ p ∈ nms, ∃ nmV : LkName, LiveNameIn stD.1 p nmV)) ∧
      (lkDecodeModel.inv rt stD (bagAdd d.bag rest) ⋆ d.mem stD env2 ⋆
        (if addD ≠ 0#64 ∧ addSz ≠ 0#64 then array64 addD nms else emp) ⋆ F) m12 ∧
      (∀ (d' : LkDecodeEnvData) (m13 : Mem 64),
        d'.bag = d.bag → sfSafeEnvInv stD env2 d' →
        (lkDecodeModel.inv rt stD (bagAdd d'.bag rest) ⋆ d'.mem stD env2 ⋆
          (if addD ≠ 0#64 ∧ addSz ≠ 0#64 then array64 addD nms else emp) ⋆ F) m13 →
        LkIndStage13Post budSub den CorePres env lkenv0 rt envPtr stWrap decl' self
          lps np tys m13)

/-- **Stage 12 → Stage 13 Compiled Clean-Block Discharger (`sfIndStage12_to_stage13_cleanCommit`)**:
connects `LkIndStage12Post` directly into `MR 107`'s `sfIndStage13_cleanInductBlock_conj_compiled`
on `sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block"`, delivering
`Q12 r m13 ∧ LkIndStage13Post ... m13`! -/
theorem sfIndStage12_to_stage13_cleanCommit {budSub : VBudget}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {den : Env.InductiveCicBridge.LkHeapDen} {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv0 : LkEnv} {rt envPtr stWrap decl' self : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {m12 : Mem 64} {pool2 env2 addD addSz : BitVec 64} {Q12 : Post [i32]}
    (hSt12 : LkIndStage12Post budSub den CorePres env lkenv0 rt envPtr stWrap decl' self
      lps np tys m12)
    (hp2 : ∃ R, (cell64 (self + 8#64) pool2 ⋆ R) m12)
    (he2 : ∃ R, (cell64 (self + 16#64) env2 ⋆ R) m12)
    (ha2 : ∃ R, (cell64 (self + 240#64) addD ⋆ R) m12)
    (hs2 : ∃ R, (cell64 (self + 248#64) addSz ⋆ R) m12)
    (hCall : sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12 Q12 (fun _ _ _ _ => False)) :
    sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12
      (fun r m13 => Q12 r m13 ∧
        LkIndStage13Post budSub den CorePres env lkenv0 rt envPtr stWrap decl' self
          lps np tys m13)
      (fun _ _ _ _ => False) := by
  rcases hSt12 with ⟨hClean⟩
  obtain ⟨stD, rest, d, nms, F, hEnvD, hNmsD, hmD, hPostD⟩ := hClean hp2 he2 ha2 hs2
  exact sfIndStage13_cleanInductBlock_conj_compiled hnd hCall
    ⟨stD, rest, d, nms, F, hEnvD, hNmsD, hmD,
      fun _ d' m13 _ hbag' hEnv' hm13 => hPostD d' m13 hbag' hEnv' hm13⟩

/-- **Final Stage 13 Postcondition Discharger (`sfIndStage13_to_phase1RunFacts_and_owned`)**:
derives the exact `SfIndNonLoopStages6.st13_facts` postcondition (`SfIndStateOwned`,
`den.denEnv m13 envPtr lkenv'`, `CorePres stWrap decl' m13`, full
`LkIndPhase1RunFacts InBound7 budSub lkenv0 lkenv' env lps np tys vd okInd`, and canonical prelude
uniqueness) directly from `LkIndStage13Post`! -/
theorem sfIndStage13_to_phase1RunFacts_and_owned {budSub : VBudget}
    {den : Env.InductiveCicBridge.LkHeapDen} {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv0 : LkEnv} {rt envPtr stWrap decl' self : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {m13 : Mem 64}
    (h13 : LkIndStage13Post budSub den CorePres env lkenv0 rt envPtr stWrap decl' self
      lps np tys m13) :
    SfIndStateOwned den CorePres rt envPtr self m13 ∧
    ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
      den.denEnv m13 envPtr lkenv' ∧ CorePres stWrap decl' m13 ∧
      LkIndPhase1RunFacts InBound7 budSub lkenv0 lkenv' env lps np tys vd okInd ∧
      (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
        vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC) := by
  rcases h13 with ⟨hOwn, lkenv', vd, okInd, added, hDen, hCp, hC7, hDom, hCls, hSynth,
    hSt8, hSt9, hSt11, hCanon⟩
  refine ⟨hOwn, lkenv', vd, okInd, hDen, hCp, ?_, hCanon⟩
  have hExt : LkEnvExtends lkenv0 lkenv' := hDom.1
  refine
    { nonempty := hC7.nonempty
    , lps_nodup := hC7.lps_nodup
    , uvars_eq := hC7.uvars_eq
    , nparams_eq := hC7.nparams_eq
    , types_len := hC7.types_len
    , level_wf := hC7.level_wf
    , names_nodup := hC7.names_nodup
    , names_fresh := hC7.names_fresh
    , names_match := hC7.names_match
    , params_wf := hC7.params_wf
    , indices_wf := hC7.indices_wf
    , largeElim_iff := hC7.largeElim_iff
    , isK_iff := hC7.isK_iff
    , ctors_wf := hC7.ctors_wf
    , synth_closed := hSynth
    , ok_valid := hC7.ok_valid
    , quotInit_eq := hExt.1
    , trustLevel_eq := hExt.2.1
    , preserves_old := hExt.2.2
    , domain_closed := lkIndAddedDomain_to_domainClosed hDom hCls
    , entries_ok := ?_ }
  intro d lkIt vIt hlkIt hvIt
  obtain ⟨hNmEq, hCtLen, hIndTy, hCtorTys⟩ := hC7.type_shapes d lkIt vIt hlkIt hvIt
  obtain ⟨⟨iv, hIvFind, hIv1, hIv2, _, hIv3, hIv4, hIv5, hIv6, hIv7, hIv8, hIv9, hIv10⟩,
    hIvTr⟩ := hSt8 d lkIt vIt hlkIt hvIt
  obtain ⟨⟨rv, hRvFind, hRv1, hRv2, hRv3, hRv4, hRv5, hRv6, hRv7, hRv8, hRvRules⟩,
    hRvTr⟩ := hSt11 d lkIt vIt hlkIt hvIt
  refine ⟨hNmEq, hCtLen, hIndTy,
    ⟨iv, hIvFind, hIv1, hIv2, hIv3, hIv4, hIv5, hIv6, hIv7, hIv8, hIv9, hIv10, hIvTr iv hIvFind⟩,
    ?_,
    ⟨rv, hRvFind, hRv1, hRv2, hRv3, hRv4, hRv5, hRv6, hRv7, hRv8, hRvRules, hRvTr rv hRvFind⟩⟩
  intro ci lkC vC hlkC hvC
  obtain ⟨hCNm, cty', u, hCtyTr, hCtyEq⟩ := hCtorTys ci lkC vC hlkC hvC
  obtain ⟨⟨cv, hCvFind, hCv1, hCv2, _, hCv3, hCv4, hCv5, hCv6, hCv7⟩, hCvTr⟩ :=
    hSt9 d lkIt vIt ci lkC vC hlkIt hvIt hlkC hvC
  exact ⟨hCNm,
    ⟨cty', u, trExprS_mono_env (VEnv.le_refl _) hExt.2.2 hCtyTr, hCtyEq⟩,
    ⟨cv, hCvFind, hCv1, hCv2, hCv3, hCv4, hCv5, hCv6, hCv7, hCvTr cv hCvFind⟩⟩

/-- **Conditional `SfIndCoreStagesInner7` Assembly (`sfIndCoreStagesInner7_of_early_and_late5`)**:
conditionally assembles `SfIndCoreStagesInner7` via `MR 108`'s `sfIndCoreStagesInner7_of_loops8`
given caller-supplied `hStateNew` providing Stages `0–7`, the parametric late-stage harness
`SfIndLateLoopSem5` (Stages `8–12`), and Stage-12/13 contracts `LkIndStage12Post`/`LkIndStage13Post`
(wiring `MR 107`'s `sfIndStage13_cleanInductBlock_conj_compiled` and
`sfIndStage13_to_phase1RunFacts_and_owned`). -/
theorem sfIndCoreStagesInner7_of_early_and_late5 {budSub : VBudget}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hStateNew : ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      lkIndStateNewSpec (lkIndPreK 13 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkIndStateNewSpec (lkIndPreK 13 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m
        (fun (self, ()) m' => Q (self, ()) m' ∧
          (self ≠ 0#64 →
            ∃ (StInv : Fin 14 → Mem 64 → Prop) (lkenv11 : LkEnv) (vd : VInductDecl)
              (n0 n8 n9 n11 : Nat),
              StInv 0 m' ∧
              (∀ {m0}, StInv 0 m0 →
                (∀ p R, (cell64 (self + 8#64) p ⋆ R) m0 → p = pool) ∧
                (∀ e R, (cell64 (self + 16#64) e ⋆ R) m0 → e = envPtr)) ∧
              (∀ {m0 lpsP}, StInv 0 m0 → (∃ R, (cell64 (self + 72#64) lpsP ⋆ R) m0) →
                (∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
                  LkNatPairCompat NatAt m0 ∧ LkNameMemDet NatAt m0 ∧
                  lkNameListMemAt NatAt m0 nms lpsP ∧ nms.Nodup) →
                StInv 1 m0) ∧
              LkIndLoopOkSpec
                (lkAddIndCheckTypesSpec
                  (lkIndPreK 28 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro))
                rt self (StInv 1) (StInv 2) ∧
              LkIndLoopOkSpec
                (lkAddIndInitProjsEtaSpec
                  (Env.InductiveWp5.cSpec
                    (lkIndPreK 35 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
                    "lean__add_inductive_fn__is_rec" ty2 tyExpB))
                rt self (StInv 2) (StInv 3) ∧
              (∀ {m3 Q3}, StInv 3 m3 →
                lkIndInitKTargetSpec (self, ()) m3 Q3 (fun _ _ _ _ => False) →
                lkIndInitKTargetSpec (self, ()) m3
                  (fun (rc, ()) m4 => Q3 (rc, ()) m4 ∧ (rc = 0#32 → StInv 4 m4))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m4 Q4}, StInv 4 m4 →
                lkIndCheckLargeElimSpec (self, ()) m4 Q4 (fun _ _ _ _ => False) →
                lkIndCheckLargeElimSpec (self, ()) m4
                  (fun (rc, ()) m5 => Q4 (rc, ()) m5 ∧ (rc = 0#32 → StInv 5 m5))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m5 Q5}, StInv 5 m5 →
                lkIndInitElimLevelSpec
                  (Env.InductiveWp5.cSpec
                    (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
                    "lk_ind_mk_u_name" [i64] [i64])
                  (Env.InductiveWp5.cSpec
                    (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
                    "lk_name_append_index_after" [i64, i64, i64] [i64])
                  (self, ()) m5 Q5 (fun _ _ _ _ => False) →
                lkIndInitElimLevelSpec
                  (Env.InductiveWp5.cSpec
                    (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
                    "lk_ind_mk_u_name" [i64] [i64])
                  (Env.InductiveWp5.cSpec
                    (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
                    "lk_name_append_index_after" [i64, i64, i64] [i64])
                  (self, ()) m5
                  (fun (rc, ()) m6 => Q5 (rc, ()) m6 ∧ (rc = 0#32 → StInv 6 m6))
                  (fun _ _ _ _ => False)) ∧
              LkIndLoopOkSpec
                (lkAddIndChkCtorsSpec
                  (lkIndPreK 32 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro))
                rt self (StInv 6) (StInv 7) ∧
              SfIndLateLoopSem5 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den lkenv lkenv11
                env rt envPtr self lps np n0 n8 n9 n11 tys vd StInv ∧
              (∀ {m12}, StInv 12 m12 →
                LkIndStage12Post budSub den CorePres env lkenv rt envPtr stWrap decl' self
                  lps np tys m12) ∧
              (∀ {m13},
                LkIndStage13Post budSub den CorePres env lkenv rt envPtr stWrap decl' self
                  lps np tys m13 → StInv 13 m13) ∧
              (∀ {m13}, StInv 13 m13 →
                LkIndStage13Post budSub den CorePres env lkenv rt envPtr stWrap decl' self
                  lps np tys m13)))
        (fun _ _ _ _ => False)) :
    SfIndCoreStagesInner7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den DenIndDecl
      CorePres env lkenv rt pool envPtr opsPtr lps np tys := by
  refine sfIndCoreStagesInner7_of_loops8 hΨm ?_
  intro stWrap decl' m Q hDen hDecl hCp hSn
  refine lkIndStateNewSpec_mono (hStateNew hDen hDecl hCp hSn) fun ⟨self, ⟨⟩⟩ m' ⟨hq, hnn⟩ =>
    ⟨hq, fun hself => ?_⟩
  obtain ⟨StInv, lkenv11, vd, n0, n8, n9, n11, hSt0, hPin, hS1, hOk2, hOk3, hS4, hS5, hS6, hOk7,
    hLate, h12Post, h13In, h13Out⟩ := hnn hself
  refine ⟨StInv, hSt0, ?_, sfIndLoopOkObligs8_of_early3_late5 hOk2 hOk3 hOk7 hLate⟩
  refine
    { st0_pin := hPin
    , stage1_upgrade := hS1
    , stage4_kTarget := hS4
    , stage5_largeElim := hS5
    , stage6_elimLevel := hS6
    , stage13_cleanCommit := fun h12 hp2 he2 ha2 hs2 hCall => by
        rcases h12Post h12 with ⟨hClean⟩
        obtain ⟨stD, rest, d, nms, F, hEnvD, hNmsD, hmD, hPostD⟩ := hClean hp2 he2 ha2 hs2
        exact sfIndStage13_cleanInductBlock_conj_compiled hnd hCall
          ⟨stD, rest, d, nms, F, hEnvD, hNmsD, hmD,
            fun _ d' m13 _ hbag' hEnv' hm13 => h13In (hPostD d' m13 hbag' hEnv' hm13)⟩
    , st13_facts := fun h13 => sfIndStage13_to_phase1RunFacts_and_owned (h13Out h13) }

/-! ## 3. All 6 `bs_kissat` Inductive Shapes (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`)
& Canonical Agreement -/

/-- Exact pure `VInductDecl` definitions for all 6 `bs_kissat` inductive shapes (`False`, `Nat`,
`String`, `UInt64`, `ByteArray`, `Eq`), agreeing definitionally with `canonFalseDecl` and
`canonEqDecl`. -/
@[expose] def bsKissatVInductDecl : BsKissatIndShape → VInductDecl
  | .indFalse => canonFalseDecl
  | .indNat =>
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    , types :=
        [{ name := VName.mkStr1 "Nat", indices := []
         , ctors :=
             [ { name := VName.mkStr2 "Nat" "zero", fields := [], fieldSorts := [], indices := [] }
             , { name := VName.mkStr2 "Nat" "succ"
               , fields := [.const (VName.mkStr1 "Nat") []]
               , fieldSorts := [.succ .zero], indices := [] } ] }] }
  | .indString =>
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    , types :=
        [{ name := VName.mkStr1 "String", indices := []
         , ctors :=
             [{ name := VName.mkStr2 "String" "mk"
              , fields := [.const (VName.mkStr1 "ByteArray") []]
              , fieldSorts := [.succ .zero], indices := [] }] }] }
  | .indUInt64 =>
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    , types :=
        [{ name := VName.mkStr1 "UInt64", indices := []
         , ctors :=
             [{ name := VName.mkStr2 "UInt64" "mk"
              , fields := [.const (VName.mkStr1 "Nat") []]
              , fieldSorts := [.succ .zero], indices := [] }] }] }
  | .indByteArray =>
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    , types :=
        [{ name := VName.mkStr1 "ByteArray", indices := []
         , ctors :=
             [{ name := VName.mkStr2 "ByteArray" "mk"
              , fields := [.const (VName.mkStr1 "Nat") []]
              , fieldSorts := [.succ .zero], indices := [] }] }] }
  | .indEq => canonEqDecl

/-- Exact Stage 8–11 metadata, flag-packing, and recursor-count agreement across ALL 6
`bs_kissat` inductive shapes (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`)! -/
theorem bsKissatVInductDecl_meta_exact (s : BsKissatIndShape) :
    let vd := bsKissatVInductDecl s
    let md := bsKissatIndMeta s
    vd.numParams = md.numParams.toNat ∧
    vd.types.length = 1 ∧
    vd.types.map (fun it => it.indices.length) = [md.numIndices.toNat] ∧
    vd.types.map (fun it => it.ctors.length) = [md.numCtors.toNat] ∧
    vd.allCtors.length = md.numCtors.toNat ∧
    vd.isRec = md.isRec ∧
    vd.largeElim = (md.hasLargeElim ≠ 0#32) ∧
    vd.isK = (md.isKTarget ≠ 0#32) ∧
    vd.recUvars = vd.uvars + 1 ∧
    lkIndStage8Flags (if md.isRec then 1#32 else 0#32)
      md.isUnsafe md.isImpred md.isKTarget md.hasLargeElim md.hasProj md.hasEta =
      bsKissatIndShape_indValFlags s ∧
    lkIndStage11RecFlags md.isKTarget md.isUnsafe = (if s = .indEq then 1#32 else 0#32) := by
  cases s <;>
    simp only [bsKissatVInductDecl, bsKissatIndMeta, bsKissatIndShape_indValFlags,
      bsKissatIndShape_baseFlags, canonFalseDecl, canonEqDecl, lkIndStage8Flags,
      lkIndStage11RecFlags, VInductDecl.numParams, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.recUvars,
      VExpr.hasConst, List.contains, List.elem, List.any, List.map, List.length, List.append_nil,
      vName_mkStr1_beq_sl] <;>
    decide

/-- Exact canonical prelude hook agreement for ALL 6 `bs_kissat` inductive shapes (`False` equals
`canonFalseDecl`, `Eq` equals `canonEqDecl`, and `Nat`/`String`/`UInt64`/`ByteArray` are disjoint
from all 4 canonical prelude declarations `canonEqDecl`/`canonIffDecl`/`canonNonemptyDecl`/
`canonFalseDecl`)! -/
theorem bsKissatVInductDecl_canon_agree (s : BsKissatIndShape) :
    ∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
      vdC.allDeclaredNames = (bsKissatVInductDecl s).allDeclaredNames →
      bsKissatVInductDecl s = vdC := by
  have hNe : ∀ a b : String, a ≠ b → ∀ l1 l2 : List VName,
      VName.mkStr1 a :: l1 ≠ VName.mkStr1 b :: l2 := fun a b hab l1 l2 h => by
    injection h with h1 _
    exact hab ((vName_mkStr1_eq_iff_sl a b).mp h1)
  intro vdC hmem heq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  cases s <;> rcases hmem with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso
       simp only [bsKissatVInductDecl, canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl,
         vNameEq, vNameIff, vNameNonempty, VInductDecl.allDeclaredNames, List.map_cons,
         List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
         List.nil_append] at heq
       exact hNe _ _ (by decide) _ _ heq)

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 SfIndLateLoopSem5
#assert_std3 sfIndLateLoopSem5_to_ok5
#assert_std3 sfIndLateLoopSem5_to_stages5
#assert_std3 sfIndLoopOkObligs8_of_early3_late5
#assert_std3 LkIndStage13Post
#assert_std3 LkIndStage12Post
#assert_std3 sfIndStage12_to_stage13_cleanCommit
#assert_std3 sfIndStage13_to_phase1RunFacts_and_owned
#assert_std3 sfIndCoreStagesInner7_of_early_and_late5
#assert_std3 bsKissatVInductDecl
#assert_std3 bsKissatVInductDecl_meta_exact
#assert_std3 bsKissatVInductDecl_canon_agree

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateTop
