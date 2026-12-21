/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapReachMpzTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Bucket 1 Unconditional Leaf Plug (`SingleFile/UnivKissat10Bucket1Plug`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`).

Plugs MR 106 (`UnivLeafQuotSafeCore.sfCanonΓL1_has_env_add_quot_safe` +
`lkEnvAddQuotSafeSpec_hQuotSafe`) directly into MR 101 (`UnivSafeSnapReachMpzTop`'s
`SfAddDeclLeafQuotSlot`, which already plugged MR 98's `lk_env_update_clean_single` and
MR 76's `lk_expr_check_structural`), plus `UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup`:

1. **Unconditional All-3-Leaf Slot Discharge (`sfUncondQuotSlot`, `sfUncondLeaf2Slot`,
   `sfUncondLeaf2DeclSpec`, `SfUncondLeaf2ModeVHookHyp`):**
   permanently discharges ALL THREE add-decl leaf safety obligations (`hStSafe = 0`,
   `hUpdSafe = 0`, `hQuotSafe = 0`, and `hndRt = 0`) from real compiled C0 inside
   `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`), with `@[expose]` definitional
   transparency so `.declSpec = sfUncondLeaf2DeclSpec ...` holds by `rfl`.
2. **Parametric `invMs` + `0`-Leaf-Hypothesis Bucket 1 Snap Builders & Capstones:**
   - `sfSafeSnap3Slots_of_reachMpz_uncondLeaf2`: builds `SfSafeSnap3Slots` from parametric
     `SfSnapTc4ReachMpzBridge invMs`, `addIndGlue`, `hModeVHook`, `hMvSafe`, and `hNbSafe` with
     `0` leaf hypotheses.
   - `sfSnapPlainStepSafeHyp_of_reachMpz_uncondLeaf2` (+ `sfAdCodeSpec` weakening): builds plain
     step safety from `tc4` and `addIndGlue` (`0` leaf hypotheses, `0` Mode-V / proof-gate
     hypotheses).
   - `sfSnapModeVStepSafeHyp_of_reachMpz_uncondLeaf2` (+ `sfAdCodeSpec` weakening): builds
     Mode-V step safety from `tc4`, `addIndGlue`, `hModeVHook`, and `hMvSafe` (`0` leaf
     hypotheses).
   - `lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_domChecked`,
     `lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_domChecked`, and
     `lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_and_kissat_domChecked`:
     arena + Kissat `[bvSolveVerifiedBin]` capstones with `0` leaf hypotheses.
3. **Genuine `0`-Hypothesis (`isForall = false`) Compile-Time `#eval`-Verified Witness
   (`wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp`):**
   simultaneously executes real compiled `lk_expr_check_structural`,
   `lk_env_update_clean_single`, AND `lk_env_add_quot` on a single concrete finite `Mem 64`
   inside `sfCanonΓL1 lkSfRtLiveMod witQuotRo` (`0` mocks, `XPost := False`) and verifies
   definitional transparency (`rfl`) of `sfUncondLeaf2Slot` and
   `sfSafeSnap3Slots_of_reachMpz_uncondLeaf2`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10Bucket1Plug

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridgeGcdPow
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsEnvMut Env.QuotProofs
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.AddDeclProofs
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkCps lkCps_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineWpFullRec
open Accel.Qbe3WpKernelSound Accel.Hook.ProofGateSpec
open Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2 FullWpPlain FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivCanonAxiomsWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeWrap
open UnivTcWhnfDeepWpBase hiding LiveFootprint
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv UnivTcTotalTermInvOps UnivTcTotalTermClose
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeAddDeclHelpers UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivLeafUpdQuotSafeUpd
open UnivLeafQuotSafeCore
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVTotalSafeCb UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivSafeAddIndGlueBase hiding sfSafeMvTcInv sfSafeMvTcInv_init
open UnivSafeAddIndGlueBaseWp UnivSafeAddIndGlueBuilders
open UnivSafeAddIndGlueInd UnivSafeAddIndGlueProofGate
open UnivSafeSnapPrepBase UnivSafeSnapPrepTop
open UnivSafeSnapTcTotalBase UnivSafeSnapTcTotalBridge UnivSafeSnapTcTotalTop
open UnivSafeSnapFinalBase UnivSafeSnapFinalTop
open UnivSafeSnapReachMpzTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10Bucket1Plug leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain lkEnvAddDeclExtSpec lkSfCheckDeclHooksSpec

public section

/-! ## 1. Unconditional Discharge of All Three Leaf Safety Obligations (`0` Leaf Hyps) -/

/-- Transparent (`@[expose]`) unconditional discharge of
`UnivSafeSnapReachMpzTop.SfAddDeclLeafQuotSlot` directly inside `sfCanonΓL1 lkSfRtLiveMod ro`
from real compiled `lk_env_add_quot` (`sfCanonΓL1_has_env_add_quot_safe`,
`lkEnvAddQuotSafeSpec_mono`, `lkEnvAddQuotSafeSpec_hQuotSafe`, and
`UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup`). -/
@[expose] def sfUncondQuotSlot (ro : RoState) (rt : BitVec 64) :
    SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt where
  S_quot := lkEnvAddQuotSafeSpec
  hQM := lkEnvAddQuotSafeSpec_mono
  hQuotHas := sfCanonΓL1_has_env_add_quot_safe ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  hQuotSafe := fun hEnv hm hQ => lkEnvAddQuotSafeSpec_hQuotSafe hEnv hm hQ

/-- Transparent (`@[expose]`) unconditional discharge of ALL THREE leaf safety obligations
(`lk_expr_check_structural`, `lk_env_update_clean_single`, AND `lk_env_add_quot`) directly inside
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` leaf hypotheses, `0` mocks)! -/
@[expose] def sfUncondLeaf2Slot (ro : RoState) (rt : BitVec 64) :
    SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt :=
  sfReachMpzLeafSlot ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup (sfUncondQuotSlot ro rt)

/-- Concrete unconditional 3-leaf declaration-hook spec
(`sfCheckDeclHooksInSpec` with `lkExprCheckStructuralSafeSpec`,
`lkEnvUpdateCleanSingleSafeSpec`, and `lkEnvAddQuotSafeSpec` all permanently plugged in;
definitionally equal to `sfReachMpzDeclSpec ... (sfUncondQuotSlot ro rt)` by `rfl`). -/
abbrev sfUncondLeaf2DeclSpec (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec

/-- Monotonicity of `sfUncondLeaf2DeclSpec`. -/
theorem sfUncondLeaf2DeclSpec_mono (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) :
    SpecMono (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  sfCheckDeclHooksInSpec_mono lkExprCheckStructuralSafeSpec_mono
    lkEnvUpdateCleanSingleSafeSpec_mono lkEnvAddQuotSafeSpec_mono

/-- Canonical `sf3bEnvAt ... sf3bPreDeclsHooks` membership of `"lk_sf_check_decl_hooks"` at
`sfUncondLeaf2DeclSpec` with all three leaf `.Has` proofs unconditionally discharged from
`sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sf3b_has_uncondLeaf2DeclSpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro)) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  sf3b_has_checkDeclHooksInSpec deps modeV ro hL1Le
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
    lkExprCheckStructuralSafeSpec_mono lkEnvUpdateCleanSingleSafeSpec_mono
    lkEnvAddQuotSafeSpec_mono
    (sfCanonΓL1_has_expr_check_structural_safe ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
    (sfCanonΓL1_has_env_update_clean_single_safe ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
    (sfCanonΓL1_has_env_add_quot_safe ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)

/-- Exact Mode-V split-body hook-step obligation on `sfUncondLeaf2DeclSpec`, parameterized by
both discharged oracles (`SfSnapPlainRunOracle` and `SfSnapModeVAccelOracle`), with `0` leaf
slot arguments. -/
abbrev SfUncondLeaf2ModeVHookHyp
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (ra : SfSnapRoAddrs ro) {rt : BitVec 64} : Prop :=
  SfReachMpzModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra
    (sfUncondQuotSlot ro rt)

/-! ## 2. Parametric `invMs` + `0`-Leaf-Hypothesis Bucket 1 Snap Builders & Capstones -/

/-- **Master Bucket-1 Unconditional-Leaf Convergence Builder
(`sfSafeSnap3Slots_of_reachMpz_uncondLeaf2`):** builds `SfSafeSnap3Slots` from parametric
`SfSnapTc4ReachMpzBridge invMs`, `addIndGlue`, `hModeVHook`, `hMvSafe`, and `hNbSafe` with
ALL THREE leaf safety obligations (`hStSafe`, `hUpdSafe`, `hQuotSafe`) AND `hndRt`
unconditionally discharged (`0` leaf hypotheses; `.declSpec = sfUncondLeaf2DeclSpec ...` by
`rfl`). -/
@[expose] def sfSafeSnap3Slots_of_reachMpz_uncondLeaf2
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hModeVHook : SfUncondLeaf2ModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra
      (rt := rt))
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt)
    (hNbSafe : SfFinalNbProofSafeHyp L1Mod L2PlainMod semL2Plain ro rt) :
    SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt :=
  sfSafeSnap3Slots_of_reachMpz_and_quot UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup ra tc4
    addIndGlue (sfUncondQuotSlot ro rt) hModeVHook hMvSafe hNbSafe

/-- **Plain-Mode Parametric `invMs` + `0`-Leaf-Hypothesis Snap
(`sfSnapPlainStepSafeHyp_of_reachMpz_uncondLeaf2`):** discharges `SfSnapPlainStepSafeHyp` on
`sfUncondLeaf2DeclSpec` from parametric `SfSnapTc4ReachMpzBridge invMs` and `addIndGlue` (`0`
leaf hypotheses, `0` Mode-V / proof-gate hypotheses). -/
theorem sfSnapPlainStepSafeHyp_of_reachMpz_uncondLeaf2
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfSnapPlainStepSafeHyp
      (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfSnapPlainStepSafeHyp_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hfl hsc ra tc4 addIndGlue
    (sfUncondQuotSlot ro rt)

/-- Plain-mode parametric `invMs` + `0`-leaf-hypothesis snap weakened onto full
`sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_reachMpz_uncondLeaf2
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfSnapPlainStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hfl hsc ra tc4 addIndGlue
    (sfUncondQuotSlot ro rt)

/-- **Mode-V Parametric `invMs` + `0`-Leaf-Hypothesis Snap
(`sfSnapModeVStepSafeHyp_of_reachMpz_uncondLeaf2`):** discharges `SfSnapModeVStepSafeHyp` on
`sfUncondLeaf2DeclSpec` over unified `sfSnapEnvInv`, `sfSnapTcInv`, and
`lkDecodeModeVBlkInv sfSafeMvTcInv` from parametric `SfSnapTc4ReachMpzBridge invMs`, `addIndGlue`,
`hModeVHook`, and compiled `hMvSafe` (`0` leaf hypotheses, `0` unused NativeBin hypotheses). -/
theorem sfSnapModeVStepSafeHyp_of_reachMpz_uncondLeaf2
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64} {mvBytes : List UInt8}
    (hMvMetaAll : ∀ mvM, univDecodeModeVBlobPure mvBytes = some mvM → SfModeVBlobSafeMeta mvM)
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hModeVHook : SfUncondLeaf2ModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra
      (rt := rt))
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt) :
    SfSnapModeVStepSafeHyp
      (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mvBytes :=
  sfSnapModeVStepSafeHyp_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hfl hsc ra hMvMetaAll tc4 addIndGlue
    (sfUncondQuotSlot ro rt) hModeVHook hMvSafe

/-- Mode-V parametric `invMs` + `0`-leaf-hypothesis snap weakened onto full
`sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_reachMpz_uncondLeaf2
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64} {mvBytes : List UInt8}
    (hMvMetaAll : ∀ mvM, univDecodeModeVBlobPure mvBytes = some mvM → SfModeVBlobSafeMeta mvM)
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hModeVHook : SfUncondLeaf2ModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra
      (rt := rt))
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt) :
    SfSnapModeVStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mvBytes :=
  sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hfl hsc ra hMvMetaAll tc4 addIndGlue
    (sfUncondQuotSlot ro rt) hModeVHook hMvSafe

/-- Direct `UnivPolicyEnforceWpArena` parametric `invMs` + `0`-leaf-hypothesis Mode-V + Plain
`hbody` capstone on `sfCanonΓ`: discharges `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`,
`hMvTcInit`, `hMvTcLoc`, `hSafePlainOut`, AND `hSafeMvOut` with `0` leaf hypotheses
(`hStSafe = 0`, `hUpdSafe = 0`, `hQuotSafe = 0`, `hndRt = 0`). -/
theorem lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_domChecked
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (scrBufs[0]!).1)
    (hModeVHook : (inBufs[1]!).1 ≠ 0#64 →
      SfUncondLeaf2ModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra
        (rt := (scrBufs[0]!).1))
    (hMvSafe : (inBufs[1]!).1 ≠ 0#64 →
      SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfSnapPlainStepSafeHyp S_declIn UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv
        (scrBufs[0]!).1)
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfSnapModeVStepSafeHyp S_declIn sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
        (scrBufs[0]!).1 ra.pCb ra.pExec ins[1]!) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_reachMpz_domChecked deps api hL2Sub modeV ro hL1Le
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hfl hsc ra tc4 addIndGlue
    (sfUncondQuotSlot ro (scrBufs[0]!).1) hModeVHook hMvSafe hInM hDom hin hscr hnwi hMvMetaAll
    hm hStep hSafePlainIn hSafeMvIn

/-- Pass-2 NativeBin (`sfCanonΓWithNb`) parametric `invMs` + `0`-leaf-hypothesis Mode-V + Plain
`hbody` capstone via `wpRoInd_sfCanonΓ_to_withNb`. -/
theorem lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_domChecked
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (hModeVHook : (inBufs[1]!).1 ≠ 0#64 →
      SfUncondLeaf2ModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro ra
        (rt := (scrBufs[0]!).1))
    (hMvSafe : (inBufs[1]!).1 ≠ 0#64 →
      SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfSnapPlainStepSafeHyp S_declIn UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv
        (scrBufs[0]!).1)
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfSnapModeVStepSafeHyp S_declIn sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
        (scrBufs[0]!).1 ra.pCb ra.pExec ins[1]!) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_domChecked deps api hL2Sub ro bins hL1Le
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hfl hsc ra tc4 addIndGlue
    (sfUncondQuotSlot ro (scrBufs[0]!).1) hModeVHook hMvSafe hInM hDom hin hscr hnwi hMvMetaAll
    hm hStep hSafePlainIn hSafeMvIn

/-- **Combined Pass-2 `sfCanonΓWithNb` Arena + Kissat (`[bvSolveVerifiedBin]`) Parametric
`invMs` + `0`-Leaf-Hypothesis Capstone
(`lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_and_kissat_domChecked`):**
simultaneously delivers the Mode-V/Plain `lk_sf_check_arena_native.body` WP on
`sfCanonΓWithNb ... [bvSolveVerifiedBin] ro` AND the `lk_sf_native_bin_cb`
`SfModeVAccelCbTotalSafe` discharge with `0` leaf hypotheses (`hStSafe = 0`, `hUpdSafe = 0`,
`hQuotSafe = 0`, `hndRt = 0`). -/
theorem lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_and_kissat_domChecked
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {pNbCb : BitVec 64}
    (hNbCb : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (hModeVHook : SfUncondLeaf2ModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro ra
      (rt := (scrBufs[0]!).1))
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec (scrBufs[0]!).1)
    (hNbSafe : SfFinalNbProofSafeHyp L1Mod L2PlainMod semL2Plain ro (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfSnapPlainStepSafeHyp S_declIn UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv
        (scrBufs[0]!).1)
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfSnapModeVStepSafeHyp S_declIn sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
        (scrBufs[0]!).1 ra.pCb ra.pExec ins[1]!) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin]) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) ∧
    (∀ (cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64),
      SfModeVAccelCbTotalSafe
        (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r [bvSolveVerifiedBin]) ro)
        (scrBufs[0]!).1 pNbCb cbCtx
        (SfNativeBinCtxInv ro [bvSolveVerifiedBin] (scrBufs[0]!).1 cbCtx blk pins np tbl trBuf
          singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)
        (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H)) :=
  lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_and_kissat_domChecked deps api hL2Sub ro
    hL1Le UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hfl hsc ra hNbCb tc4 addIndGlue
    (sfUncondQuotSlot ro (scrBufs[0]!).1) hModeVHook hMvSafe hNbSafe hInM hDom hin hscr hnwi
    hMvMetaAll hm hStep hSafePlainIn hSafeMvIn

end

/-! ## 3. Genuine `0`-Hypothesis (`isForall = false`) All-3-Leaf Concrete Execution Witness -/

private theorem liveExpr_of_liveCVal_b1 {H : LkHeapMap} {p : BitVec 64} {cv : LkConstantVal}
    (h : cv.Realizes H LkPersistMap.empty p) :
    ∃ (e : BitVec 64) (eV : LkExpr), LiveExprIn H e eV := by
  rcases cv with ⟨nm, lps, ty⟩
  obtain ⟨_, _, tp, _, _, _, hty⟩ := h
  exact ⟨tp, ty, hty⟩

private theorem liveExpr_of_liveCInfo_b1 {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) :
    ∃ (e : BitVec 64) (eV : LkExpr), LiveExprIn H e eV := by
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, isu⟩; obtain ⟨_, _, _, _, hcv⟩ := h; exact liveExpr_of_liveCVal_b1 hcv
  | defnInfo v =>
    rcases v with ⟨cv, val, hints, safety, all⟩
    obtain ⟨_, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_b1 hcv
  | thmInfo v =>
    rcases v with ⟨cv, val, all⟩
    obtain ⟨_, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_b1 hcv
  | opaqueInfo v =>
    rcases v with ⟨cv, val, isu, all⟩
    obtain ⟨_, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_b1 hcv
  | quotInfo v =>
    rcases v with ⟨cv, kind⟩; obtain ⟨_, _, _, _, hcv⟩ := h; exact liveExpr_of_liveCVal_b1 hcv
  | inductInfo v =>
    rcases v with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_b1 hcv
  | ctorInfo v =>
    rcases v with ⟨cv, ind, cidx, np, nf, iu⟩
    obtain ⟨_, _, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_b1 hcv
  | recInfo v =>
    rcases v with ⟨cv, all, np, ni, nm, nmin, rules, k, iu⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_b1 hcv

public section

/-- **Master `0`-Hypothesis (`isForall = false`) All-3-Leaf Witness
(`wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp`):** simultaneously certifies on real compiled C0
inside `sfCanonΓL1 lkSfRtLiveMod UnivLeafQuotSafeWitness.witQuotRo` (`0` mocks, `0`
`Env.override`, `XPost := False`):
1. Canonical `.Has` membership for ALL THREE leaves (`"lk_expr_check_structural"`,
   `"lk_env_update_clean_single"`, and `"lk_env_add_quot"`) at their unconditional total-safety
   specs;
2. A SINGLE concrete finite `Mem 64` `m` inhabiting `sfSafeEnvInv`, `LiveCInfoIn`, `LiveExprIn`,
   and `lkDecodeModel.inv rt st (bagAdd ed.bag rest) ⋆ ed.mem st envRaw ⋆ F` on which ALL THREE
   real compiled functions (`lk_expr_check_structural`, `lk_env_update_clean_single`, AND
   `lk_env_add_quot`) execute directly inside `sfCanonΓL1 lkSfRtLiveMod witQuotRo` preserving
   their exact `SfAddDeclLeafTotalSafe` postconditions; and
3. Definitional (`rfl`) transparency of `sfUncondLeaf2Slot` and
   `sfSafeSnap3Slots_of_reachMpz_uncondLeaf2` for arbitrary parametric `invMs`. -/
theorem wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp :
    let ro := UnivLeafQuotSafeWitness.witQuotRo
    let Γ1 := sfCanonΓL1 lkSfRtLiveMod ro
    -- (1) All 3 real compiled leaf specs simultaneously in `sfCanonΓL1 lkSfRtLiveMod witQuotRo`:
    (Γ1.Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec ∧
     Γ1.Has "lk_env_update_clean_single" lkEnvUpdateCleanSingleSafeSpec ∧
     Γ1.Has "lk_env_add_quot" lkEnvAddQuotSafeSpec) ∧
    -- (2) Single concrete finite `Mem 64` firing ALL 3 real compiled leaves in `Γ1`:
    (∃ (rt envRaw ci e : BitVec 64) (ciV : LkConstInfo) (eV : LkExpr)
        (st : DecodeSt) (rest : Bag) (ed : LkDecodeEnvData) (F : Mem 64 → Prop) (m : Mem 64),
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw ed ∧
      LiveCInfoIn st.1 ci ciV ∧
      LiveExprIn st.1 e eV ∧
      (lkDecodeModel.inv rt st (bagAdd ed.bag rest) ⋆ ed.mem st envRaw ⋆ F) m ∧
      Γ1 "lk_expr_check_structural" [i64, i64] [i32] (rt, e, ()) m
        (fun (_, ()) m' =>
          (lkDecodeModel.inv rt st (bagAdd ed.bag rest) ⋆ ed.mem st envRaw ⋆ F) m')
        (fun _ _ _ _ => False) ∧
      Γ1 "lk_env_update_clean_single" [i64, i64, i64, i64] [i32] (rt, 0#64, envRaw, ci, ()) m
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData),
            LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
            UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envRaw ed' ∧
            (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd ed'.bag rest)) ⋆
              ed'.mem st' envRaw ⋆ F) m')
        (fun _ _ _ _ => False) ∧
      Γ1 "lk_env_add_quot" [i64, i64, i64] [i32] (rt, 0#64, envRaw, ()) m
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData),
            LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
            UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envRaw ed' ∧
            (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd ed'.bag rest)) ⋆
              ed'.mem st' envRaw ⋆ F) m')
        (fun _ _ _ _ => False)) ∧
    -- (3) Definitional transparency of `sfUncondLeaf2Slot` &
    --     `sfSafeSnap3Slots_of_reachMpz_uncondLeaf2`:
    (∀ (rt : BitVec 64),
      let lf := sfUncondLeaf2Slot ro rt
      lf.S_st = lkExprCheckStructuralSafeSpec ∧
      lf.S_upd = lkEnvUpdateCleanSingleSafeSpec ∧
      lf.S_quot = lkEnvAddQuotSafeSpec) ∧
    (∀ (Ix : Type) (invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred)
        (ro' : RoState) (ra : SfSnapRoAddrs ro') (rt : BitVec 64)
        (tc4 : SfSnapTc4ReachMpzBridge invMs lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
          id id true ro' rt)
        (addIndGlue : SfFinalAddIndGlueSlot lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
          id id true ro' rt)
        (hModeVHook : SfUncondLeaf2ModeVHookHyp lkSfRtLiveMod lkSfTcEngineSccMod
          lkSfTcEngineSccMod id id true ro' ra (rt := rt))
        (hMvSafe : SfFinalMvProofSafeHyp lkSfRtLiveMod lkSfTcEngineSccMod id ro' ra.pExec rt)
        (hNbSafe : SfFinalNbProofSafeHyp lkSfRtLiveMod lkSfTcEngineSccMod id ro' rt),
      let slots := sfSafeSnap3Slots_of_reachMpz_uncondLeaf2 ra tc4 addIndGlue hModeVHook
        hMvSafe hNbSafe
      slots.declSpec =
        sfUncondLeaf2DeclSpec lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true ro' ∧
      slots.hLeaf.S_st = lkExprCheckStructuralSafeSpec ∧
      slots.hLeaf.S_upd = lkEnvUpdateCleanSingleSafeSpec ∧
      slots.hLeaf.S_quot = lkEnvAddQuotSafeSpec) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hStHas := sfCanonΓL1_has_expr_check_structural_safe UnivLeafQuotSafeWitness.witQuotRo hnd
  have hUpdHas := sfCanonΓL1_has_env_update_clean_single_safe UnivLeafQuotSafeWitness.witQuotRo hnd
  have hQuotHas := sfCanonΓL1_has_env_add_quot_safe UnivLeafQuotSafeWitness.witQuotRo hnd
  refine ⟨⟨hStHas, hUpdHas, hQuotHas⟩, ?_, fun _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨pMut, pAxDecl, pSlots, st, m, _, _, _, _, _, hEnv, _, _, hm⟩ :=
    UnivDeclStepTotalSafeWitness.wit_stepSafe_delCap16_quotInitFalse_zero_hyp
  let ed := UnivDeclStepTotalSafeWitness.witEnvData pSlots pAxDecl 0#32
  let td := LkDecodeTcStateData.init 1#64
    (TypeChecker.EngineWpState.lkTcEnvVerTag UnivDeclStepTotalSafeWitnessBase.witEnvRaw 0#64)
  let rest := bagAdd td.bag (bagAdd (bagSingle pMut) (bagSingle pAxDecl))
  let F := td.mem st UnivDeclStepTotalSafeWitnessBase.witStRaw
    UnivDeclStepTotalSafeWitnessBase.witRt 0#64 UnivDeclStepTotalSafeWitnessBase.witEnvRaw
  have hpSlotsNe : pSlots ≠ 0#64 := fun h0 => by
    have := hEnv.2.1 h0; simp [UnivDeclStepTotalSafeWitness.witEnvData] at this
  have hOccMem : (⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ : LkEnvSlot) ∈ ed.slots := by
    change _ ∈ (List.replicate 16 LkEnvSlot.empty).set
      UnivDeclStepTotalSafeWitness.witEnvSlotIdx _
    have hlt : UnivDeclStepTotalSafeWitness.witEnvSlotIdx <
        (List.replicate 16 LkEnvSlot.empty).length := by decide
    have hget : ((List.replicate 16 LkEnvSlot.empty).set
        UnivDeclStepTotalSafeWitness.witEnvSlotIdx
        ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩)[
        UnivDeclStepTotalSafeWitness.witEnvSlotIdx]'(by simpa using hlt) =
        ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ := List.getElem_set_self hlt
    rw [← hget]; exact List.getElem_mem _
  obtain ⟨_, ci, _, _, hci, _⟩ :=
    (hEnv.2.2 hpSlotsNe).2.2.2.2.2.2.2.2.2.2.1 _ hOccMem (by decide : (1#64 &&& 3#64) = 1#64)
  obtain ⟨e, eV, he⟩ := liveExpr_of_liveCInfo_b1 hci
  refine ⟨UnivDeclStepTotalSafeWitnessBase.witRt, UnivDeclStepTotalSafeWitnessBase.witEnvRaw,
    pAxDecl, e, ci, eV, st, rest, ed, F, m, hEnv, hci, he, hm, ?_, ?_, ?_⟩
  · exact hStHas _ _ _ _
      ⟨st, bagAdd ed.bag rest, eV, ed.mem st UnivDeclStepTotalSafeWitnessBase.witEnvRaw ⋆ F,
        he, by rw [← sep_assoc]; exact hm, fun _ _ hm' => by rw [sep_assoc]; exact hm'⟩
  · exact hUpdHas _ _ _ _
      (lkEnvUpdateCleanSingleSafeSpec_hUpdSafe hEnv hci hm fun _ st' ex' ed' _ hPr hE' hm' =>
        ⟨st', ex', ed', hPr, hE', hm'⟩)
  · exact hQuotHas _ _ _ _
      (lkEnvAddQuotSafeSpec_hQuotSafe hEnv hm fun _ st' ex' ed' _ hPr hE' hm' =>
        ⟨st', ex', ed', hPr, hE', hm'⟩)

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false`) & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 sfUncondQuotSlot
#assert_std3 sfUncondLeaf2Slot
#assert_std3 sfUncondLeaf2DeclSpec
#assert_std3 sfUncondLeaf2DeclSpec_mono
#assert_std3 sf3b_has_uncondLeaf2DeclSpec
#assert_std3 SfUncondLeaf2ModeVHookHyp
#assert_std3 sfSafeSnap3Slots_of_reachMpz_uncondLeaf2
#assert_std3 sfSnapPlainStepSafeHyp_of_reachMpz_uncondLeaf2
#assert_std3 sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_reachMpz_uncondLeaf2
#assert_std3 sfSnapModeVStepSafeHyp_of_reachMpz_uncondLeaf2
#assert_std3 sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_reachMpz_uncondLeaf2
#assert_std3 lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_and_kissat_domChecked
#assert_std3 wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10Bucket1Plug
