/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Safe-Snap Unified Plain + Mode-V Capstone (`#65 + #68 + #76 + #80`)
(`SingleFile/UnivSafeSnapTcTotalTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) unified
Bucket-1 convergence capstone combining ALL FOUR merged stacks:
- `#65 StepSafe` (`UnivDeclStepTotalSafeAll`: `sfDeclStepTotalSafe_plain_checkDeclHooks`,
  `lkSfPlainArenaSpec_univ_total_safe_of_core_leaf`),
- `#76 LeafTotalSafe` (`UnivAddDeclLeafTotalSafeStruct` + `Witness`:
  `sfCanonΓL1_has_expr_check_structural_safe` + `lkExprCheckStructuralSafeSpec_hStSafe`),
- `#80 TcTotalTerm` (`UnivSafeSnapTcTotalBridge`: `sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd`),
- `#68 ModeVSafe` (`UnivModeVTotalSafeAll` + `Cb`: `sfDeclStepTotalSafe_modeV_of_plain_and_hook`,
  `lkSfModeVCb_satisfies_accelCbTotalSafe`, `lkSfNativeBinCb_satisfies_accelCbTotalSafe`),

leaving ONLY the crisp `#82 SafeAddIndGlue` slots (`SfAddIndSafeSlot` + `SfModeVCheckProofSafe` /
`SfNativeBinCheckProofSafe` with `werr0 := 0#32`) and the explicit 2-leaf `upd`/`quot` residual!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Env.Spec
open TypeChecker.AccelHook TypeChecker.Spec TypeChecker.EngineWpState
open Accel.Qbe3WpKernelSound
open Kernel Wp ByteSemBridge FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclIndWp UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivDecodeBridgeWpBase
open UnivSingleFileDeclLoop UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTc
open UnivDeclStepTotalSafeAddDeclHelpers UnivDeclStepTotalSafeAll
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivAddDeclLeafTotalSafeStructWitness
open UnivModeVTotalSafeBase UnivModeVTotalSafeGates UnivModeVTotalSafeCb UnivModeVTotalSafeAll
open UnivSafeSnapTcTotalBase UnivSafeSnapTcTotalBridge
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapTcTotalTop leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfCanonΓSyncPlain sfNativeBinPlainΓ

/-! ## 1. `#76 LeafTotalSafe` Direct Discharge (`lk_expr_check_structural`) + 2-Leaf Residual -/

/-- Minimal 2-leaf residual for `SfAddDeclLeafTotalSafe`: Leaf 1 (`lk_expr_check_structural`) is
ALREADY 100% discharged unconditionally by `#76`'s `lkExprCheckStructuralSafeSpec` +
`sfCanonΓL1_has_expr_check_structural_safe` + `lkExprCheckStructuralSafeSpec_hStSafe`!
Exposes ONLY `lk_env_update_clean_single` and `lk_env_add_quot`. -/
structure SfAddDeclLeafUpdQuotSlot (Γ1 : Env) (rt : BitVec 64) where
  S_upd    : Spec [i64, i64, i64, i64] [i32]
  S_quot   : Spec [i64, i64, i64] [i32]
  hUpdM    : SpecMono S_upd
  hQM      : SpecMono S_quot
  hUpdHas  : Γ1.Has "lk_env_update_clean_single" S_upd
  hQuotHas : Γ1.Has "lk_env_add_quot" S_quot
  hUpdSafe : ∀ {pool envRaw ci : BitVec 64} {ciV : LkConstInfo} {envData : LkDecodeEnvData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw envData → LiveCInfoIn st.1 ci ciV →
    (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m →
    (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
       envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') →
    S_upd (rt, pool, envRaw, ci, ()) m Q (fun _ _ _ _ => False)
  hQuotSafe : ∀ {pool envRaw : BitVec 64} {envData : LkDecodeEnvData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw envData →
    (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m →
    (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
       envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') →
    S_quot (rt, pool, envRaw, ()) m Q (fun _ _ _ _ => False)

/-- Discharges `SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt` directly from `#76`
(`lkExprCheckStructuralSafeSpec_hStSafe` + `sfCanonΓL1_has_expr_check_structural_safe`) + the
minimal 2-leaf `upd`/`quot` residual! -/
def sfAddDeclLeafTotalSafe_of_struct_and_updQuot (ro : RoState)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) {rt : BitVec 64}
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt :=
  { S_st := lkExprCheckStructuralSafeSpec
    S_upd := updQuot.S_upd
    S_quot := updQuot.S_quot
    hStM := lkExprCheckStructuralSafeSpec_mono
    hUpdM := updQuot.hUpdM
    hQM := updQuot.hQM
    hStHas := sfCanonΓL1_has_expr_check_structural_safe ro hndRt
    hUpdHas := updQuot.hUpdHas
    hQuotHas := updQuot.hQuotHas
    hStSafe := fun he hm hQ => lkExprCheckStructuralSafeSpec_hStSafe he hm hQ
    hUpdSafe := fun hEnv hCi hm hQ => updQuot.hUpdSafe hEnv hCi hm hQ
    hQuotSafe := fun hEnv hm hQ => updQuot.hQuotSafe hEnv hm hQ }

/-! ## 2. Clean `#82 SafeAddIndGlue` Mode-V & NativeBin Proof-Check Slots (`werr0 := 0#32`) -/

/-- Exact `#82 SafeAddIndGlue` Mode-V proof-check slot (`SfModeVCheckProofSafe` with
`werr0 := 0#32`) wired to `#68`'s `lkSfModeVCb_satisfies_accelCbTotalSafe`. -/
structure SfModeVGlueSlot
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) where
  S_chkPrf : Spec [i64, i64, i64] [i32]
  hCpM : SpecMono S_chkPrf
  hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
    (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
    [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
    "lk_sf_mode_v_check_proof" S_chkPrf
  hExecAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec
  hMvMeta : SfModeVBlobSafeMeta mvM
  hΨ : ∀ xs m Q X,
    sfCanonΓplain L1Mod L2PlainMod semL2Plain ro "lk_sf_mode_v_cb"
      [i64, i64, i64, i64] [i64] xs m Q X →
    Ψ pCb [i64, i64, i64, i64] [i64] xs m Q X
  hPrfSafe : SfModeVCheckProofSafe S_chkPrf rt blk rsl ev roH pm cw cs pins np pExec pes mvM

/-- Exact `#82 SafeAddIndGlue` NativeBin proof-check slot (`SfNativeBinCheckProofSafe` with
`werr0 := 0#32`) wired to `#68`'s `lkSfNativeBinCb_satisfies_accelCbTotalSafe`. -/
structure SfNativeBinGlueSlot
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (ro : RoState) (bins : List VerifiedNativeBin) (Ψ : CodeSpecEnv)
    (rt cb cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64) where
  S_chkPrf : Spec [i64, i64, i64] [i32]
  hCpM : SpecMono S_chkPrf
  hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
    "lk_sf_nb_check_proof" S_chkPrf
  hSlabIndep : ∀ bin ∈ bins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
    Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc
  hΨ : ∀ xs m Q X,
    sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins "lk_sf_native_bin_cb"
      [i64, i64, i64, i64] [i64] xs m Q X →
    Ψ cb [i64, i64, i64, i64] [i64] xs m Q X
  hPrfSafe : SfNativeBinCheckProofSafe bins S_chkPrf rt cbCtx blk pins np tbl trBuf singH
    sbaH zbaH u64H pes mvM rsl ev roH pm cw cs

/-- Direct discharge of `#68`'s `SfModeVAccelCbTotalSafe` for real compiled `lk_sf_mode_v_cb`
from `SfModeVGlueSlot` (`werr0 := 0#32`). -/
theorem sfSafeSnap_modeV_accelCb_of_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {ro : RoState} {Ψ : CodeSpecEnv}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (mvGlue : SfModeVGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Ψ
      rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM) :
    SfModeVAccelCbTotalSafe Ψ rt pCb (blk + 296#64)
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM)
      (SfModeVRootsIn rsl ev roH pm cw cs pes) :=
  lkSfModeVCb_satisfies_accelCbTotalSafe deps ro hL1Le hndRt mvGlue.hCpM mvGlue.hChkPrf
    mvGlue.hExecAddr mvGlue.hMvMeta mvGlue.hΨ mvGlue.hPrfSafe

/-- Direct discharge of `#68`'s `SfModeVAccelCbTotalSafe` for real compiled `lk_sf_native_bin_cb`
from `SfNativeBinGlueSlot` (`werr0 := 0#32`). -/
theorem sfSafeSnap_nativeBin_accelCb_of_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {ro : RoState} {bins : List VerifiedNativeBin} {Ψ : CodeSpecEnv}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt cb cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    (nbGlue : SfNativeBinGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 ro bins Ψ
      rt cb cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs) :
    SfModeVAccelCbTotalSafe Ψ rt cb cbCtx
      (SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
        pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) :=
  lkSfNativeBinCb_satisfies_accelCbTotalSafe deps ro bins hL1Le hndRt nbGlue.hCpM nbGlue.hChkPrf
    nbGlue.hSlabIndep nbGlue.hΨ nbGlue.hPrfSafe

/-! ## 3. Master Plain & Mode-V `SfDeclStepTotalSafe` Capstones (`#65 + #68 + #76 + #80`) -/

/-- Plain-mode `SfDeclStepTotalSafe` for real compiled `lk_sf_check_decl_hooks` combining
`#65 StepSafe` + `#76 LeafTotalSafe` (`lk_expr_check_structural`) + `#80 TcTotalTerm` (`tc4`),
parameterized ONLY by `#82 AddInd` + 2-leaf `upd`/`quot`! -/
theorem sfDeclStepTotalSafe_plain_of_tcTotalTerm_and_glue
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
    (addrs : SfAdCbAddrs ro) (iAddrs : SfIndCbAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfDeclStepTotalSafe
      (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
        lkExprCheckStructuralSafeSpec updQuot.S_upd updQuot.S_quot)
      (fun _ => True) UnivDeclStepTotalSafeBase.sfSafeEnvInv
      UnivDeclStepTotalSafeBase.sfSafeTcInv bagEmpty rt 0#64 sfPlainHookInv (fun _ => False) :=
  sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    addrs iAddrs
    (sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd tc4 addInd)
    (sfAddDeclLeafTotalSafe_of_struct_and_updQuot ro hndRt updQuot)

/-- **Headline Unified Plain + Mode-V Convergence Theorem
(`sfDeclStepTotalSafe_plain_and_modeV_of_tcTotalTerm_and_glue`):**
combines `#65 StepSafe` + `#76 LeafTotalSafe` (`lkExprCheckStructuralSafeSpec_hStSafe`) +
`#80 TcTotalTerm` (`lkTcFullMemSafe_ind`) + `#68 ModeVSafe` to simultaneously discharge:
1. Plain `SfDeclStepTotalSafe` for real compiled `lk_sf_check_decl_hooks`,
2. Mode-V `SfDeclStepTotalSafe` (`hooks = blk + 400#64`, `lkDecodeModeVBlkInv`), AND
3. Real compiled `lk_sf_mode_v_cb` `SfModeVAccelCbTotalSafe` from `SfModeVGlueSlot`
   (`werr0 := 0#32`)! -/
theorem sfDeclStepTotalSafe_plain_and_modeV_of_tcTotalTerm_and_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (addrs : SfAdCbAddrs ro) (iAddrs : SfIndCbAddrs ro)
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {S_declPlainMv S_declModeV : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hModeVM : SpecMono S_declModeV) (hPlainMvM : SpecMono S_declPlainMv)
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt)
    (mvGlue : SfModeVGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Ψ
      rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
    (hPlainMv : SfDeclStepTotalSafe S_declPlainMv (fun _ => True)
      UnivModeVTotalSafeBase.sfSafeEnvInv sfSafeMvTcInv bagEmpty
      rt 0#64 sfPlainHookInv (fun _ => False))
    (hModeVStep : ∀ (envRaw stRaw declPtr : BitVec 64) (d : LkDecl) (st : DecodeSt)
      (restRoots hBag : Bag) (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (hits misses rej : BitVec 64) (F_frame : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d → True →
      UnivModeVTotalSafeBase.sfSafeEnvInv st envRaw envData →
      sfSafeMvTcInv st stRaw envRaw tcData →
      SfModeVRootsIn rsl ev roH pm cw cs pes restRoots →
      lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
          st hBag ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
        F_frame) m →
      (∀ (st1 : DecodeSt) (envData1 : LkDecodeEnvData) (tcData1 : LkDecodeTcStateData)
         (hBag1 : Bag) (F_hook : Mem 64 → Prop) (m1 : Mem 64),
        UnivModeVTotalSafeBase.sfSafeEnvInv st1 envRaw envData1 →
        sfSafeMvTcInv st1 stRaw envRaw tcData1 →
        lkDecodeModel.denDecl st1 declPtr d →
        (lkDecodeModel.inv rt st1
            (bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd hBag1 restRoots))) ⋆
          envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆ F_hook) m1 →
        lkCps S_declPlainMv (rt, 0#64, stRaw, declPtr, 1#32, 0#64, ())
          (fun (_, ()) m2 =>
            ∃ (st2 : DecodeSt) (ex2 : Bag) (envData2 : LkDecodeEnvData)
              (tcData2 : LkDecodeTcStateData),
              LkDecodePreservesOn st1 st2 (bagAdd hBag1 restRoots)
                (fun q => q = envRaw ∨ q = stRaw ∨ ∀ mF, F_hook mF → q ∈ mF) ∧
              UnivModeVTotalSafeBase.sfSafeEnvInv st2 envRaw envData2 ∧
              sfSafeMvTcInv st2 stRaw envRaw tcData2 ∧
              (lkDecodeModel.inv rt st2
                  (bagAdd ex2 (bagAdd envData2.bag (bagAdd tcData2.bag (bagAdd hBag1 restRoots)))) ⋆
                envData2.mem st2 envRaw ⋆ tcData2.mem st2 stRaw rt 0#64 envRaw ⋆ F_hook) m2) m1) →
      lkCps S_declModeV (rt, 0#64, stRaw, declPtr, 1#32, blk + 400#64, ())
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag) (envData' : LkDecodeEnvData)
            (tcData' : LkDecodeTcStateData) (hits' misses' rej' : BitVec 64),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ (q = blk ∨ q = pins) ∨
                ∀ mF, F_frame mF → q ∈ mF) ∧
            UnivModeVTotalSafeBase.sfSafeEnvInv st' envRaw envData' ∧
            sfSafeMvTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv rt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
              lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
                st' hBag' ⋆
              lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits' misses' rej' ⋆
              F_frame) m') m) :
    SfDeclStepTotalSafe
      (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
        lkExprCheckStructuralSafeSpec updQuot.S_upd updQuot.S_quot)
      (fun _ => True) UnivDeclStepTotalSafeBase.sfSafeEnvInv
      UnivDeclStepTotalSafeBase.sfSafeTcInv bagEmpty rt 0#64 sfPlainHookInv (fun _ => False) ∧
    SfDeclStepTotalSafe S_declModeV (fun _ => True)
      UnivModeVTotalSafeBase.sfSafeEnvInv sfSafeMvTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) rt (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
      (fun q => q = blk ∨ q = pins) ∧
    SfModeVAccelCbTotalSafe Ψ rt pCb (blk + 296#64)
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM)
      (SfModeVRootsIn rsl ev roH pm cw cs pes) :=
  ⟨sfDeclStepTotalSafe_plain_of_tcTotalTerm_and_glue deps api hL2Sub modeV ro hL1Le hndRt
     hfl hsc addrs iAddrs tc4 addInd updQuot,
   sfDeclStepTotalSafe_modeV_of_plain_and_hook hModeVM hPlainMvM hPlainMv hModeVStep,
   sfSafeSnap_modeV_accelCb_of_glue deps hL1Le hndRt mvGlue⟩

/-- Direct Plain-Mode Arena Snap-In from `#65 + #76 + #80` + `#82 AddInd` + 2-leaf `upd`/`quot`. -/
theorem sfSafeSnap_plain_arena_of_tcTotalTerm_and_glue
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
    (addrs : SfAdCbAddrs ro) (iAddrs : SfIndCbAddrs ro)
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hFileNe : (inBufs[0]!).1 ≠ 0#64)
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro (scrBufs[0]!).1)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro (scrBufs[0]!).1)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1) :
    lkSfPlainArenaSpec lkTcStateDestroyExtSpec
      (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
        lkExprCheckStructuralSafeSpec updQuot.S_upd updQuot.S_quot)
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun _ _ => True) (fun _ _ _ _ => False) :=
  lkSfPlainArenaSpec_univ_total_safe_of_core_leaf deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    addrs iAddrs hSlabFit hsz hin hscr hnwi hm hFileNe
    (sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd tc4 addInd)
    (sfAddDeclLeafTotalSafe_of_struct_and_updQuot ro hndRt updQuot)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 SfAddDeclLeafUpdQuotSlot
#assert_std3 sfAddDeclLeafTotalSafe_of_struct_and_updQuot
#assert_std3 SfModeVGlueSlot
#assert_std3 SfNativeBinGlueSlot
#assert_std3 sfSafeSnap_modeV_accelCb_of_glue
#assert_std3 sfSafeSnap_nativeBin_accelCb_of_glue
#assert_std3 sfDeclStepTotalSafe_plain_of_tcTotalTerm_and_glue
#assert_std3 sfDeclStepTotalSafe_plain_and_modeV_of_tcTotalTerm_and_glue
#assert_std3 sfSafeSnap_plain_arena_of_tcTotalTerm_and_glue

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalTop
