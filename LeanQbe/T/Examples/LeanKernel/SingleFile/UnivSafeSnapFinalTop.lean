/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Final Bucket-1 Convergence Capstone (`#64 + #65 + #68 + #76 + #80 + #83 + #85 + #91`)
(`SingleFile/UnivSafeSnapFinalTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 Bucket-1 final convergence capstone assembling ALL
`8` merged Bucket-1 stacks directly from `#80 + #91` (`SfSnapTc4RecBridge`), `#83`
(`SfFinalAddIndGlueSlot`), `#76 + #91` (`SfAddDeclLeafUpdQuotSlot`), and `#83 + #85` compiled
proof-gate safety obligations:

1. **Plain-Mode Step-Safe Snap (`sfSnapPlainStepSafeHyp_of_lower_and_updQuot`,
   `sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_lower_and_updQuot`):**
   discharges `SfSnapPlainStepSafeHyp` directly on `sfFinalDeclSpec` (and weakened onto full
   `sfAdCodeSpec`) using ONLY `tc4`, `addIndGlue`, and `updQuot` (`0` Mode-V / proof-gate hyps!).
2. **Compiled Mode-V & Kissat Oracles (`sfSnapModeVAccelOracle_of_compiled`,
   `sfSnapKissatAccelCb_of_compiled`):**
   discharges `SfSnapModeVAccelOracle` on `sfCanonΨ1b ... true ro` and Kissat
   `[bvSolveVerifiedBin]` `SfModeVAccelCbTotalSafe` on `sfModeVAndNbCodeSpec` directly from
   `SfFinalMvProofSafeHyp` / `SfFinalNbProofSafeHyp` (eliminating all `6` `S`/`SpecMono`/`.Has`
   fields unconditionally via `UnivSafeSnapFinalBase`).
3. **Mode-V Step-Safe Snap (`sfSnapModeVStepSafeHyp_of_lower_and_updQuot`,
   `sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_lower_and_updQuot`):**
   discharges `SfSnapModeVStepSafeHyp` directly on `sfFinalDeclSpec` (and `sfAdCodeSpec`) over
   unified `sfSnapEnvInv` + `sfSnapTcInv` + `lkDecodeModeVBlkInv sfSafeMvTcInv` (`0` unused
   NativeBin hyps!).
4. **`UnivPolicyEnforceWpArena` `hbody` Capstones
   (`lk_sf_check_arena_native_modeV_hbody_safeFinal_domChecked`,
   `lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_domChecked`,
   `lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked`):**
   discharges `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`, `hMvTcInit`, `hMvTcLoc`,
   `hSafePlainOut`, AND `hSafeMvOut` across `sfCanonΓ`, `sfCanonΓWithNb`, and Kissat
   `[bvSolveVerifiedBin]` via `sfSafeSnap3Slots_of_lower_and_updQuot`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Spec Env.ProofsDecl Env.ProofsEnvMut Env.QuotProofs Env.Std3CleanCacheWp Env.AddDeclProofs
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkCps lkCps_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp
open Accel.Hook.ProofGateSpec
open Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpCanon FullWpBadHdr FullWpPlain FullWpL2Api
open NativeBinCb NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivCanonAxiomsWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeWrap
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeAddDeclHelpers UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivAddDeclLeafTotalSafeStructWitness
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVTotalSafeCb UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivSafeAddIndGlueBase hiding sfSafeMvTcInv sfSafeMvTcInv_init
open UnivSafeAddIndGlueInd UnivSafeAddIndGlueProofGate
open UnivSafeSnapPrepBase UnivSafeSnapPrepTop
open UnivSafeSnapTcTotalBase UnivSafeSnapTcTotalBridge UnivSafeSnapTcTotalTop
open UnivSafeSnapFinalBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapFinalTop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain lkEnvAddDeclExtSpec lkSfCheckDeclHooksSpec

public section

/-! ## 1. Plain-Mode Final Step-Safe Snap (`#64 + #65 + #76 + #80 + #83 + #85 + #91`) -/

/-- **Headline Plain-Mode Final Snap (`sfSnapPlainStepSafeHyp_of_lower_and_updQuot`):**
discharges `SfSnapPlainStepSafeHyp` directly on `sfFinalDeclSpec` over
`UnivDeclStepTotalSafeBase.sfSafeEnvInv` + `sfSnapTcInv` (covering ALL `7` declaration kinds, OOM
rollbacks, and arbitrary `rm.delCap ≥ 0` via `#65`) from `#80 + #91` (`tc4`), `#83` (`addIndGlue`),
and `#76 + #91` (`updQuot`) — with ZERO Mode-V or proof-gate hypotheses! -/
theorem sfSnapPlainStepSafeHyp_of_lower_and_updQuot
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfSnapPlainStepSafeHyp
      (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro updQuot)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfDeclStepTotalSafe_plain_to_snapTc
    (sfCheckDeclHooksInSpec_mono lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM)
    (sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      ra.ad ra.ind (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue)
      (sfFinalLeafSlot ro hndRt updQuot))

/-- Plain-mode final snap weakened onto full `sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_lower_and_updQuot
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfSnapPlainStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        lkExprCheckStructuralSafeSpec updQuot.S_upd updQuot.S_quot)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfDeclStepTotalSafe_weaken_spec
    (fun _ _ _ _ h => sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec deps modeV ro
      lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM h)
    (fun _ h => h)
    (sfSnapPlainStepSafeHyp_of_lower_and_updQuot deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra
      tc4 addIndGlue updQuot)

/-! ## 2. Compiled Mode-V & Kissat Acceleration Oracles (`#68 + #83 + #85`) -/

/-- Direct Mode-V `SfSnapModeVAccelOracle` on `sfCanonΨ1b ... true ro` from `SfFinalMvProofSafeHyp`
(eliminating `S_mvChkPrf`, `hMvCpM`, and `hMvChkPrfHas` via `UnivSafeSnapFinalBase`!). -/
theorem sfSnapModeVAccelOracle_of_compiled {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro) {rt blk rsl ev roH pm cw cs pins np : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt)
    (hblk : blk ≠ 0#64) (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256)
    (hpins : pins ≠ 0#64) (hpes : pes.length = np.toNat) (hMvMeta : SfModeVBlobSafeMeta mvM) :
    SfSnapModeVAccelOracle L1Mod L2PlainMod semL2Plain ro rt blk rsl ev roH pm cw cs pins np
      ra.pCb ra.pExec pes mvM := by
  intro tc e stPtr envP fuel0 hits misses rej curE1 curE2 curNm inHook wpMode curErr curPad
    envData st roots hBag F m Q hrt0 hCtxNz hMvRoots hEnvSafe hE hm hOut
  exact sfModeV_accelDispatch_on_Ψ1b deps ro hL1Le hndRt ra
    (sfFinalMvCheckProofSpec_mono L1Mod L2PlainMod semL2Plain ro)
    (sfFinalMvCheckProof_has_compiled L1Mod L2PlainMod semL2Plain ro)
    hrt0 hblk hCtxNz hMvMeta hMvRoots hEnvSafe hE
    (hMvSafe blk rsl ev roH pm cw cs pins np pes mvM hblk hnp1 hnpLe hpins hpes hMvMeta) hm hOut

/-- Direct Kissat (`[bvSolveVerifiedBin]`) `SfModeVAccelCbTotalSafe` on `sfModeVAndNbCodeSpec`
from `SfFinalNbProofSafeHyp` (`werr0 := 0#32`, `0` `hpoly` hyps, `0` boilerplate `.Has` hyps!). -/
theorem sfSnapKissatAccelCb_of_compiled {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {pNbCb : BitVec 64} (hNbCb : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    (hNbSafe : SfFinalNbProofSafeHyp L1Mod L2PlainMod semL2Plain ro rt) :
    SfModeVAccelCbTotalSafe
      (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r [bvSolveVerifiedBin]) ro)
      rt pNbCb cbCtx
      (SfNativeBinCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
        u64H pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) :=
  sfKissat_nativeBinCb_accelCb_on_withNb deps ro hL1Le hndRt hNbCb
    (sfFinalNbCheckProofSpec_mono L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro)
    (sfFinalNbCheckProof_has_compiled L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro)
    (hNbSafe cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)

/-! ## 3. Mode-V Final Step-Safe Snap (`#64 + #65 + #68 + #76 + #80 + #83 + #85 + #91`) -/

/-- **Headline Mode-V Final Snap (`sfSnapModeVStepSafeHyp_of_lower_and_updQuot`):**
discharges `SfSnapModeVStepSafeHyp` directly on `sfFinalDeclSpec` over unified `sfSnapEnvInv` +
`sfSnapTcInv` + `lkDecodeModeVBlkInv sfSafeMvTcInv` from `#80 + #91` (`tc4`), `#83` (`addIndGlue`),
`#76 + #91` (`updQuot`), `hModeVHook`, and compiled Mode-V proof-gate safety `hMvSafe` (`0` unused
NativeBin hypotheses!). -/
theorem sfSnapModeVStepSafeHyp_of_lower_and_updQuot
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64} {mvBytes : List UInt8}
    (hMvMetaAll : ∀ mvM, univDecodeModeVBlobPure mvBytes = some mvM → SfModeVBlobSafeMeta mvM)
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt)
    (hModeVHook : SfFinalModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra updQuot)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt) :
    SfSnapModeVStepSafeHyp
      (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro updQuot)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mvBytes := by
  intro blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes
  have hMvMeta := hMvMetaAll mvM hMvDec
  have hPlain := sfSnapPlainStepSafeHyp_of_lower_and_updQuot deps api hL2Sub modeV ro hL1Le hndRt
    hfl hsc ra tc4 addIndGlue updQuot
  have hDeclM := sfCheckDeclHooksInSpec_mono (ro := ro)
    (Ψ := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM
  have hAccel := sfSnapModeVAccelOracle_of_compiled (rsl := rsl) (ev := ev) (roH := roH) (pm := pm)
    (cw := cw) (cs := cs) deps ro hL1Le hndRt ra hMvSafe hblk hnp1 hnpLe hpins hpes hMvMeta
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrt0 henv0 hst0 hSup _ hEnv0 hTc0 hNeed hDen hRoot hm
  obtain ⟨mH, mR, huH, hdH, hHk, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pCb ra.pExec pes mvM
        st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
       envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ F_frame)) m)
  obtain ⟨hits, misses, rej, hSplit⟩ := lkDecodeModeVBlkInv_iff_body_sep_hooks.mp hHk
  have hmSplit : (lkDecodeModel.inv rt st
      (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM
        st hBag ⋆
      lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
      F_frame) m := by
    have h0 := sep_iff.mpr ⟨mH, mR, huH, hdH, hSplit, hRest⟩; framecalc using h0
  have hPlainRun : SfSnapPlainRunOracle
      (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro updQuot)
      rt envRaw stRaw declPtr d restRoots := by
    intro st1 envData1 tcData1 hBag1 F_hook m1 hE1 hT1 hD1 hm1
    have he : sfPlainHookInv st1 bagEmpty = emp := by
      funext mx; apply propext; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    have hmPl : (lkDecodeModel.inv rt st1
        (bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd bagEmpty (bagAdd hBag1 restRoots)))) ⋆
        envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆
        sfPlainHookInv st1 bagEmpty ⋆ F_hook) m1 := by
      rw [bagAdd_empty_left, he]; framecalc using hm1
    have hPl := hPlain envRaw stRaw declPtr d st1 (bagAdd hBag1 restRoots) bagEmpty envData1 tcData1
      F_hook m1 hrt0 henv0 hst0 hSup trivial hE1 hT1 (fun _ h => by simp [bagEmpty] at h) hD1
      (bagAdd_pos_right hRoot) hmPl
    refine lkCps_mono hDeclM hPl fun ⟨_, ⟨⟩⟩ m2 h2 => ?_
    rcases h2 with ⟨st2, ex2, hb2, envData2, tcData2, hp2, hE2, hT2, hm2⟩
    obtain ⟨mP, mO, hu2, hd2, ⟨rhb, hemp⟩, hRest2⟩ := sep_iff.mp (by fperm hm2 :
      (sfPlainHookInv st2 hb2 ⋆ _) m2)
    subst rhb
    have hm2' : (lkDecodeModel.inv rt st2
        (bagAdd ex2 (bagAdd envData2.bag (bagAdd tcData2.bag (bagAdd hBag1 restRoots)))) ⋆
        envData2.mem st2 envRaw ⋆ tcData2.mem st2 stRaw rt 0#64 envRaw ⋆ F_hook) m2 := by
      have hE := sep_iff.mpr ⟨mP, mO, hu2, hd2, hemp, hRest2⟩
      rw [emp_sep, bagAdd_empty_left] at hE; framecalc using hE
    exact ⟨st2, ex2, envData2, tcData2,
      hp2.mono (fun _ h => h) (fun q hq => by
        rcases hq with rfl | rfl | hF
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hF))),
      hE2, hT2, hm2'⟩
  have hRes := hModeVHook blk rsl ev roH pm cw cs pins np pes mvM hblk hnp1 hnpLe
    hpins hpes hMvMeta hAccel envRaw stRaw declPtr d st restRoots hBag envData tcData hits misses
    rej F_frame m hrt0 henv0 hst0 hSup hEnv0 hTc0 hNeed hDen hRoot hmSplit hPlainRun
  refine lkCps_mono hDeclM hRes fun ⟨_, ⟨⟩⟩ m' h' => ?_
  rcases h' with ⟨st', ex', hBag', envData', tcData', hits', misses', rej', hp', hE', hT', hm'⟩
  have hmPack : (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pCb
      ra.pExec pes mvM st' hBag' ⋆
      (lkDecodeModel.inv rt st'
         (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
       envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ F_frame)) m' :=
    sep_mono (P := lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np
        ra.pExec pes mvM st' hBag' ⋆
      lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits' misses' rej')
      (fun _ h => lkDecodeModeVBlkInv_iff_body_sep_hooks.mpr ⟨hits', misses', rej', h⟩)
      (by framecalc using hm')
  exact ⟨st', ex', hBag', envData', tcData', hp', hE', hT', by framecalc using hmPack⟩

/-- Mode-V final snap weakened onto full `sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_lower_and_updQuot
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64} {mvBytes : List UInt8}
    (hMvMetaAll : ∀ mvM, univDecodeModeVBlobPure mvBytes = some mvM → SfModeVBlobSafeMeta mvM)
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt)
    (hModeVHook : SfFinalModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra updQuot)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt) :
    SfSnapModeVStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        lkExprCheckStructuralSafeSpec updQuot.S_upd updQuot.S_quot)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mvBytes :=
  fun blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes =>
    sfDeclStepTotalSafe_weaken_spec
      (fun _ _ _ _ h => sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec deps modeV ro
        lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM h)
      (fun _ h => h)
      (sfSnapModeVStepSafeHyp_of_lower_and_updQuot deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra
        hMvMetaAll tc4 addIndGlue updQuot hModeVHook hMvSafe
        blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes)

/-! ## 4. Direct `UnivPolicyEnforceWpArena` Final `hbody` Capstones -/

/-- **Direct `UnivPolicyEnforceWpArena` Final Mode-V + Plain `hbody` Capstone (`sfCanonΓ`):**
discharges `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`, `hMvTcInit`, `hMvTcLoc`, `hSafePlainOut`,
AND `hSafeMvOut` directly from `#80 + #91` (`tc4`), `#83` (`addIndGlue`), `#76 + #91` (`updQuot`),
and (only when `(inBufs[1]!).1 ≠ 0#64`) `hModeVHook` + `hMvSafe`! -/
theorem lk_sf_check_arena_native_modeV_hbody_safeFinal_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (scrBufs[0]!).1)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1)
    (hModeVHook : (inBufs[1]!).1 ≠ 0#64 →
      SfFinalModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra updQuot)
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
        (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro updQuot)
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
      (fun _ _ _ _ => False) := by
  have hOutM := sfCheckDeclHooksInSpec_mono (ro := ro)
    (Ψ := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM
  have hDeclOut := sf3b_has_checkDeclHooksInSpec deps modeV ro hL1Le hndRt
    lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM
    (sfCanonΓL1_has_expr_check_structural_safe ro hndRt) updQuot.hUpdHas updQuot.hQuotHas
  by_cases hmv0 : (inBufs[1]!).1 = 0#64
  · exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked
      (MvTcInv := sfSafeMvTcInv) deps api hL2Sub
      modeV ro hL1Le hndRt (by omega) (by omega) hInM hOutM hDeclOut hDom hin hscr hnwi
      (fun _ => ra.hCb) (fun _ => ra.hExec) hm hStep
      UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty sfSnapTcInv_init
      (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
      hSafePlainIn
      (fun _ => sfSnapPlainStepSafeHyp_of_lower_and_updQuot deps api hL2Sub modeV ro hL1Le hndRt
        hfl hsc ra tc4 addIndGlue updQuot)
      (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
  · exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked deps api hL2Sub
      modeV ro hL1Le hndRt (by omega) (by omega) hInM hOutM hDeclOut hDom hin hscr hnwi
      (fun _ => ra.hCb) (fun _ => ra.hExec) hm hStep
      sfSnapEnvInv_empty sfSnapTcInv_init
      (fun _ => sfSafeMvTcInv_init) (fun _ blk hblk => sfSafeMvTcInv_mvLocal _ blk hblk)
      (fun hz => absurd hz hmv0) (fun hz => absurd hz hmv0)
      hSafeMvIn
      (fun hne => sfSnapModeVStepSafeHyp_of_lower_and_updQuot deps api hL2Sub modeV ro hL1Le hndRt
        hfl hsc ra (hMvMetaAll hne) tc4 addIndGlue updQuot (hModeVHook hne) (hMvSafe hne))

/-- **Headline Pass-2 NativeBin (`sfCanonΓWithNb`) Final Mode-V + Plain `hbody` Capstone:**
lifts `lk_sf_check_arena_native_modeV_hbody_safeFinal_domChecked` onto `sfCanonΓWithNb ... bins ro`
via `wpRoInd_sfCanonΓ_to_withNb` (`0` unused hypotheses!). -/
theorem lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1)
    (hModeVHook : (inBufs[1]!).1 ≠ 0#64 →
      SfFinalModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro ra updQuot)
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
        (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro updQuot)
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
  wpRoInd_sfCanonΓ_to_withNb deps ro bins
    (lk_sf_check_arena_native_modeV_hbody_safeFinal_domChecked deps api hL2Sub true ro hL1Le
      hndRt hfl hsc ra tc4 addIndGlue updQuot hModeVHook hMvSafe hInM hDom hin hscr hnwi
      hMvMetaAll hm hStep hSafePlainIn hSafeMvIn)

/-- **Combined Pass-2 `sfCanonΓWithNb` Arena + Kissat (`[bvSolveVerifiedBin]`) Capstone via
`sfSafeSnap3Slots_of_lower_and_updQuot`:** constructs `#85`'s `SfSafeSnap3Slots` once and delivers
BOTH the `sfCanonΓWithNb` `hbody` WP AND universal Kissat `SfModeVAccelCbTotalSafe` simultaneously!
-/
theorem lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {pNbCb : BitVec 64}
    (hNbCb : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1)
    (hModeVHook : SfFinalModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro ra updQuot)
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
        (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro updQuot)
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
        (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H)) := by
  let slots := sfSafeSnap3Slots_of_lower_and_updQuot hndRt ra tc4 addIndGlue updQuot
    hModeVHook hMvSafe hNbSafe
  exact ⟨lk_sf_check_arena_native_modeV_hbody_snap3Slots_withNb_domChecked deps api hL2Sub ro
      [bvSolveVerifiedBin] hL1Le hndRt hfl hsc ra slots hInM hDom hin hscr hnwi hMvMetaAll hm
      hStep hSafePlainIn hSafeMvIn,
    fun cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs =>
      sfSnapKissatAccelCb_of_3slots deps true ro hL1Le hndRt ra hNbCb slots⟩

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfSnapPlainStepSafeHyp_of_lower_and_updQuot
#assert_std3 sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_lower_and_updQuot
#assert_std3 sfSnapModeVAccelOracle_of_compiled
#assert_std3 sfSnapKissatAccelCb_of_compiled
#assert_std3 sfSnapModeVStepSafeHyp_of_lower_and_updQuot
#assert_std3 sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_lower_and_updQuot
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeFinal_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalTop
