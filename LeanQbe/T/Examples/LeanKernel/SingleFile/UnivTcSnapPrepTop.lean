/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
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
# Wave-E6 Pre-Convergence Adapter Plugged Directly into `#77 LoopCastB7`
(`SingleFile/UnivTcSnapPrepTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) pre-convergence adapter module
pairing ALL EIGHT merged Wave-E6 `hTc` stacks (`#67 + #69 + #71 + #72 + #73 + #75 + #77 + #78`)
with merged `#77 LoopCastB7` (`UnivLoopCastB7Base` + `UnivLoopCastB7Arena`):

1. **Legacy Slots 1 & 2 Unconditionally Discharged (`sfTcSnap_slots12_discharged`):**
   - **Slot 1 (`TcBridgeCtxWf`)** is discharged by `#75` (`SfStrictCtxWfAll47Discharged`),
   - **Slot 2 (`PolyInst`)** is discharged by `#78` (`SfStrictWhnfPolyDischarged` +
     `SfStrictPolyInstPinBridge` + `sfPolyInstMasterEnv_sound`; legacy unpinned
     `SfStrictPolyInstBridge` is refuted via `obstruct_legacy_sfStrictPolyInstBridge_false`!).
2. **Pre-Convergence Step Adapter Interface (`SfTcSnapRemainingSlot`):**
   Packages the two inputs needed by the `#77 LoopCastB7` step adapter:
   - `provider`: compiled per-declaration `SfAddDeclStepProviderCastB` (carried explicitly until
     final convergence wires `SfTcSnap8MergedBundle` directly into `provider`), and
   - `step_castB7_pres`: inductive `GEnvInv` + `CastB7` step-preservation lifting
     `DeclAddOutcomeCastB` to `DeclAddOutcomeCastB7` and `SfMetaInd7GEnvExtraInv GEnvInv`.
3. **Unified Headroom-7 Declaration-Step Soundness Adapter
   (`sfTcSnap_step7_of_merged8_and_1slot`):**
   Pairs `SfTcSnap8MergedBundle` (exposing its `#75` `ctxWf47` and `#78` `polyWhnf` + `polyPin`
   witnesses) with `SfTcSnapRemainingSlot` (`provider` + `step_castB7_pres`) on compiled
   `lkSfCheckDeclHooksSpec`, advancing merged `#77`'s `SfDeclLoopInvExt
   (SfMetaInd7GEnvExtraInv GEnvInv)` + `DeclAddOutcomeCastB7` + `Sort 0..8` consistency!
4. **Direct Plug-In Adapters into Merged `#77 LoopCastB7` (`UnivLoopCastB7Arena`):**
   Take ONLY `SfTcSnapRemainingSlot` per step (`0` dead hypotheses!):
   - **`sfTcSnap_loopStep7_of_merged8_and_1slot`**: produces verbatim
     `UnivLoopCastB7Base.SfLoopStepSoundCastB7Step CanonAxOk (SfMetaInd7GEnvExtraInv GEnvInv)`,
   - **`sfTcSnap_arena_plain_castB7_of_merged8_and_1slot`**: plugs straight into
     `UnivLoopCastB7Arena.lk_sf_check_arena_native_plain_hbody_castB7_metaGEnv_total`,
   - **`sfTcSnap_arena_modeV_withNb_castB7_of_merged8_and_1slot`**: plugs straight into
     `lk_sf_check_arena_native_modeV_hbody_castB7_metaGEnv_withNb_total_domChecked`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert (lkAddDeclIndFullEnv)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono lkCps_mono lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain (sfSlabLen)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon hiding sfCanonΓ_of_L1
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7 (PinEntryTuple)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
  (TcDeltaCastMetaWf TrProjCastBCohWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop (SfStrictCtxWfAll47Discharged)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
  (SfStrictWhnfPolyDischarged SfStrictPolyInstPinBridge sfPolyInstCompiledEnv
   sfPolyInstMasterEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcSnapPrepTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Unconditional Discharge of Legacy Slots 1 (`#75`) & 2 (`#78`) -/

/-- **Slots 1 (`TcBridgeCtxWf`) & 2 (`PolyInst`) Discharged from `SfTcSnap8MergedBundle`:**
certifies that BOTH legacy slots are unconditionally closed by merged `#75` (`UnivTcCtxWfTop`) and
`#78` (`UnivPolyInstStrictTop`) with ZERO residual hypotheses! -/
theorem sfTcSnap_slots12_discharged {budSub bud env oc lkenv v okV Msem ro cfg Ψ}
    (B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    SfStrictCtxWfAll47Discharged cfg Ψ ∧
    SfStrictWhnfPolyDischarged cfg Ψ ∧
    SfStrictPolyInstPinBridge cfg Ψ ∧
    EnvSub (sfPolyInstCompiledEnv Ψ) (sfPolyInstMasterEnv ro Ψ) ∧
    TcDeltaCastMetaWf InBound8 bud env oc lkenv ∧
    TrProjCastBCohWf InBound8 bud env oc lkenv :=
  let hP := B.to_polyInst_master_unlock hΨM
  ⟨B.ctxWf47, hP.2.1, hP.2.2.1, hP.1, B.meta5.to_deltaMetaWf, B.meta5.to_trProjCastBCohWf⟩

/-! ## 2. Pre-Convergence Step Adapter Interface (`SfTcSnapRemainingSlot`) -/

/-- **Pre-Convergence Step Adapter Interface (`SfTcSnapRemainingSlot`):**
Packages the two inputs consumed by the `#77 LoopCastB7` pre-convergence adapter:
- `provider`: compiled per-declaration `SfAddDeclStepProviderCastB` (carried explicitly until final
  convergence wires `SfTcSnap8MergedBundle` directly into `provider`),
- `step_castB7_pres`: inductive preservation lifting `DeclAddOutcomeCastB` to
  `DeclAddOutcomeCastB7` and `SfMetaInd7GEnvExtraInv GEnvInv` across a checked declaration step! -/
structure SfTcSnapRemainingSlot
    (GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψr : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (decl : LkDecl) : Prop where
  provider :
    SfAddDeclStepProviderCastB Γext Ψr ro rt pool envPtr StInitMem ScratchPad ScratchOwn decl
  step_castB7_pres : ∀ {budSub8 bud8 budSub8' bud8' lkenv' env' oc'},
    budSub.LE budSub8 → bud.LE bud8 →
    WFStd3CastB7 budSub bud env oc →
    SfMetaInd7GEnvExtraInv GEnvInv budSub bud oc lkenv env →
    DeclAddOutcomeCastB budSub8 bud8 lkenv env oc decl budSub8' bud8' lkenv' env' oc' →
    ∃ budSub7' bud7',
      DeclAddOutcomeCastB7 budSub bud lkenv env oc decl budSub7' bud7' lkenv' env' oc' ∧
      SfMetaInd7GEnvExtraInv GEnvInv budSub7' bud7' oc' lkenv' env'

private theorem sfTcSnap_step7_core
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψr : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψr ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψr ro) (Ψr ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (R : SfTcSnapRemainingSlot GEnvInv Γext Ψr ro rt pool envPtr StInitMem ScratchPad ScratchOwn
      budSub bud env oc lkenv decl)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hInv7 : SfDeclLoopInvExt (SfMetaInd7GEnvExtraInv GEnvInv) rt envPtr budSub bud oc
      lkenv env H0 m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hOwn0 : SfScratchOwned ScratchOwn kept m)
    (hSup : SfSupportedDecl decl)
    (hPol : SfPhase1DeclPolicy env lkenv decl)
    (hDecl : LiveDeclIn H0 declPtr decl)
    (hRootDecl : Roots declPtr)
    (hPre : lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub7' bud7' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvExt (SfMetaInd7GEnvExtraInv GEnvInv) rt envPtr budSub7' bud7' oc'
              lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
            SfScratchOwned ScratchOwn kept m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env' ∧
            DeclAddOutcomeCastB7 budSub bud lkenv env oc decl budSub7' bud7' lkenv' env' oc' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB InBound8 bud7' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName []))))
      (fun _ _ _ _ => False) := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hInv8⟩ := sfDeclLoopInvExt_to_castB8 hInv7
  have hStep8 := lkSfCheckDeclHooksSpec_castB_sound_bounded hΨm hcs hMh hTcSt
    R.provider hInv8 hMem hOwn0 hSup hPol hDecl hRootDecl hPre
  refine lkCps_mono
    (lkSfCheckDeclHooksSpec_mono hMh.mal_mono hMh.free_mono (lkAddDeclFullBodySpec_mono Γext Ψr ro))
    hStep8 ?_
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub8', bud8', oc', lkenv', env', H', F', hInv8', hMem', hOwn', hLeH, hLeEnv, hOut8⟩ :=
    hok hrc
  obtain ⟨budSub7', bud7', hOut7, hExtra7'⟩ :=
    R.step_castB7_pres hSubLE hBudLE hInv7.1 hInv7.2.2.2.2.2.2 hOut8
  have hInv7' : SfDeclLoopInvExt (SfMetaInd7GEnvExtraInv GEnvInv) rt envPtr budSub7' bud7' oc'
      lkenv' env' H' m' :=
    ⟨hOut7.1, hOut7.2.1, hOut7.2.2.1, Spec.VEnv.le_trans hInv7.2.2.2.1 hOut7.2.2.2.1,
     hInv8'.2.2.2.2.1, hInv8'.2.2.2.2.2, hExtra7'⟩
  exact ⟨budSub7', bud7', oc', lkenv', env', H', F', hInv7', hMem', hOwn', hLeH, hLeEnv, hOut7,
    fun hF => sfDeclLoopInvExt_consistent_bounded7 hInv7' hF⟩

/-! ## 3. Unified Headroom-7 Declaration-Step Soundness Adapter -/

/-- **Wave-E6 Unified Headroom-7 Declaration-Step Soundness Adapter
(`sfTcSnap_step7_of_merged8_and_1slot`):**

Pairs **`SfTcSnap8MergedBundle`** (exposing its `#75` `ctxWf47` and `#78` `polyWhnf` + `polyPin`
witnesses) with **`SfTcSnapRemainingSlot`** (`provider : SfAddDeclStepProviderCastB` +
`step_castB7_pres`) on compiled `lkSfCheckDeclHooksSpec`, advancing merged `#77`'s
`SfDeclLoopInvExt (SfMetaInd7GEnvExtraInv GEnvInv)` + `DeclAddOutcomeCastB7` + `Sort 0..8`
logical consistency (`wfStd3CastB7_consistent`)! -/
theorem sfTcSnap_step7_of_merged8_and_1slot
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψr : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψr ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψr ro) (Ψr ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (B : SfTcSnap8MergedBundle (budSub := budSub) Msem ro cfg Ψ)
    (R : SfTcSnapRemainingSlot GEnvInv Γext Ψr ro rt pool envPtr StInitMem ScratchPad ScratchOwn
      budSub bud env oc lkenv decl)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hInv7 : SfDeclLoopInvExt (SfMetaInd7GEnvExtraInv GEnvInv) rt envPtr budSub bud oc
      lkenv env H0 m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hOwn0 : SfScratchOwned ScratchOwn kept m)
    (hSup : SfSupportedDecl decl)
    (hPol : SfPhase1DeclPolicy env lkenv decl)
    (hDecl : LiveDeclIn H0 declPtr decl)
    (hRootDecl : Roots declPtr)
    (hPre : lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub7' bud7' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvExt (SfMetaInd7GEnvExtraInv GEnvInv) rt envPtr budSub7' bud7' oc'
              lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
            SfScratchOwned ScratchOwn kept m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env' ∧
            DeclAddOutcomeCastB7 budSub bud lkenv env oc decl budSub7' bud7' lkenv' env' oc' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB InBound8 bud7' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName []))))
      (fun _ _ _ _ => False) ∧
    SfStrictCtxWfAll47Discharged cfg Ψ ∧
    SfStrictWhnfPolyDischarged cfg Ψ ∧
    SfStrictPolyInstPinBridge cfg Ψ :=
  ⟨sfTcSnap_step7_core hΨm hcs R hMh hTcSt hInv7 hMem hOwn0 hSup hPol hDecl hRootDecl hPre,
   B.ctxWf47, B.polyWhnf, B.polyPin⟩

/-! ## 4. Direct Plug-In Adapters into Merged `#77 LoopCastB7` (`UnivLoopCastB7Arena`) -/

/-- **Direct `#77 LoopCastB7` Step Adapter (`sfTcSnap_loopStep7_of_merged8_and_1slot`):**
adapts `SfTcSnapRemainingSlot` (`provider : SfAddDeclStepProviderCastB` + `step_castB7_pres`,
`0` dead hypotheses!) directly into verbatim
`UnivLoopCastB7Base.SfLoopStepSoundCastB7Step CanonAxOk (SfMetaInd7GEnvExtraInv GEnvInv)`! -/
theorem sfTcSnap_loopStep7_of_merged8_and_1slot {CanonAxOk : LkAxiomVal → Prop}
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψr : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψr ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψr ro) (Ψr ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hStepPack : ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv : LkEnv) (env : Spec.VEnv) (d : LkDecl),
      WFStd3CastB7 budSub bud env oc →
      TrEnvCastB7 budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      SfMetaInd7GEnvExtraInv GEnvInv budSub bud oc lkenv env →
      SfSupportedDecl d →
      SfTcSnapRemainingSlot GEnvInv Γext Ψr ro rt pool envPtr StInitMem ScratchPad ScratchOwn
        budSub bud env oc lkenv d) :
    SfLoopStepSoundCastB7Step CanonAxOk (SfMetaInd7GEnvExtraInv GEnvInv) StInitMem KeepFrame
      (SfScratchOwned ScratchOwn kept)
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro))
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q
    hInv7 hSup hPolOn hLiveArr hOwn hMem hPre
  have hR :=
    hStepPack budSub bud oc lkenv env d hInv7.1 hInv7.2.1 hInv7.2.2.1 hInv7.2.2.2.2.2.2 hSup
  have hMemRearr : (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆
      (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) ⋆ F_used) m := by
    fperm hMem
  have hCap := sfTcSnap_step7_core hΨm hcs hR hMh hTcSt hInv7
    (Roots := fun q => q ∈ (p :: ps)) hMemRearr hOwn hSup (sfDeclPolicyOn_to_phase1 hPolOn)
    (sfDeclsLiveIn_head hLiveArr) List.mem_cons_self hPre
  refine lkCps_mono
    (lkSfCheckDeclHooksSpec_mono hMh.mal_mono hMh.free_mono (lkAddDeclFullBodySpec_mono Γext Ψr ro))
    hCap ?_
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub7', bud7', oc', lkenv', env', H', F', hInv7', hMem', hOwn',
    hLeH, hLeEnv, hOut7, _⟩ := hok hrc
  have hTail : SfDeclsLiveIn ps ds H' := sfDeclsLiveIn_tail_mono_on hLiveArr hLeH
  have hArr' : (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
      StInitMem st rt pool envPtr ⋆
      SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F')) m' := by
    have hM0 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F')) m' := by
      fperm hMem'
    have hM1 : ((cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F')) m' :=
      sep_mono (fun _ ha => sfDeclsArrayMem_cons_split ha) hM0
    fperm hM1
  exact ⟨budSub7', bud7', oc', lkenv', env', H',
    cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv7', hOwn', hLeEnv, hOut7, hTail, hArr'⟩

/-- **Direct Plug-In into Merged `#77 LoopCastB7` Plain Arena Total-Safety Bridge
(`sfTcSnap_arena_plain_castB7_of_merged8_and_1slot`):**
wires `sfTcSnap_loopStep7_of_merged8_and_1slot` straight into
`UnivLoopCastB7Arena.lk_sf_check_arena_native_plain_hbody_castB7_metaGEnv_total`! -/
theorem sfTcSnap_arena_plain_castB7_of_merged8_and_1slot
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψr : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψr ro))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψr ro) (Ψr ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hMh : ∀ slabPtr, SfMHeapFrameOk slabPtr S_mal S_free sfScratchPad (sfScratchOwn slabPtr))
    (hTcSt : ∀ slabPtr, SfTcStateFrameOk slabPtr S_stInit S_stDest sfTcStateInitMem
      (sfScratchOwn slabPtr))
    (hInM : SpecMono (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro)))
    (hOutM : SpecMono (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro)))
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro)))
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hG0 : GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStepPack : ∀ (slabPtr envRaw : BitVec 64)
      (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv : LkEnv) (env : Spec.VEnv) (d : LkDecl),
      WFStd3CastB7 budSub bud env oc →
      TrEnvCastB7 budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      SfMetaInd7GEnvExtraInv GEnvInv budSub bud oc lkenv env →
      SfSupportedDecl d →
      SfTcSnapRemainingSlot GEnvInv Γext Ψr ro slabPtr 0#64 envRaw sfTcStateInitMem
        sfScratchPad (sfScratchOwn slabPtr) budSub bud env oc lkenv d)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hSafeIn : ∀ slabPtr,
      SfDeclStepTotalSafe
        (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro))
        (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False))
    (hSafeOut : ∀ slabPtr,
      SfDeclStepTotalSafe
        (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro))
        (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv GEnvInv) ins[0]!))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_hbody_castB7_metaGEnv_total deps api hL2Sub modeV ro hL1Le hndRt
    hfl hsc hSlabFit hInM hOutM hDeclOut hsz hin hscr hnwi hm hG0
    (fun slabPtr envRaw _ _ =>
      sfTcSnap_loopStep7_of_merged8_and_1slot hΨm hcs (hMh slabPtr) (hTcSt slabPtr)
        (hStepPack slabPtr envRaw))
    hEnvInit hTcInit hSafeIn hSafeOut

/-- **Direct Plug-In into Merged `#77 LoopCastB7` Pass-2 NativeBin Mode-V Arena Capstone
(`sfTcSnap_arena_modeV_withNb_castB7_of_merged8_and_1slot`):**
wires `sfTcSnap_loopStep7_of_merged8_and_1slot` straight into
`lk_sf_check_arena_native_modeV_hbody_castB7_metaGEnv_withNb_total_domChecked`!
-/
theorem sfTcSnap_arena_modeV_withNb_castB7_of_merged8_and_1slot
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (bins : List NativeBinCb.VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψr : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψr ro))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψr ro) (Ψr ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hMh : ∀ slabPtr, SfMHeapFrameOk slabPtr S_mal S_free sfScratchPad (sfScratchOwn slabPtr))
    (hTcSt : ∀ slabPtr, SfTcStateFrameOk slabPtr S_stInit S_stDest sfTcStateInitMem
      (sfScratchOwn slabPtr))
    (hInM : SpecMono (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro)))
    (hOutM : SpecMono (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro)))
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro)))
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe
        (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro))
        (fun _ => True) EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe
        (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro))
        (fun _ => True) EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψr ro))
          (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψr ro))
          (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hG0 : GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStepPack : ∀ (slabPtr envRaw : BitVec 64)
      (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv : LkEnv) (env : Spec.VEnv) (d : LkDecl),
      WFStd3CastB7 budSub bud env oc →
      TrEnvCastB7 budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      SfMetaInd7GEnvExtraInv GEnvInv budSub bud oc lkenv env →
      SfSupportedDecl d →
      SfTcSnapRemainingSlot GEnvInv Γext Ψr ro slabPtr 0#64 envRaw sfTcStateInitMem
        sfScratchPad (sfScratchOwn slabPtr) budSub bud env oc lkenv d) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv GEnvInv) ins[0]!))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB7_metaGEnv_withNb_total_domChecked deps api hL2Sub ro
    bins hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hEnvInit hTcInit
    hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut hG0
    (fun slabPtr _ envRaw _ _ =>
      sfTcSnap_loopStep7_of_merged8_and_1slot hΨm hcs (hMh slabPtr) (hTcSt slabPtr)
        (hStepPack slabPtr envRaw))

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 sfTcSnap_slots12_discharged
#assert_std3 SfTcSnapRemainingSlot
#assert_std3 sfTcSnap_step7_of_merged8_and_1slot
#assert_std3 sfTcSnap_loopStep7_of_merged8_and_1slot
#assert_std3 sfTcSnap_arena_plain_castB7_of_merged8_and_1slot
#assert_std3 sfTcSnap_arena_modeV_withNb_castB7_of_merged8_and_1slot

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepTop
