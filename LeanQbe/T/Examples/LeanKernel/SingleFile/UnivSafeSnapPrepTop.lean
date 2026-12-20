/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStruct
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
# Wave-E6 Pre-Convergence Minimal 3-Slot Total-Safety Bundle & Arena Snap-Ins
(`SingleFile/UnivSafeSnapPrepTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 pre-convergence capstone defining the minimal 3-slot
residual bundle **`SfSafeSnap3Slots`** and proving **`sfSnapPlainStepSafe_of_3slots`** and
**`sfSnapModeVStepSafe_of_3slots`**:

1. **Exact Target Obligations (`SfSnapPlainStepSafeHyp` & `SfSnapModeVStepSafeHyp`):**
   Definitionally identical (`rfl`) to the `hSafePlain*` / `hSafeMv*` `SfDeclStepTotalSafe`
   obligations of `UnivPolicyEnforceWpArena` and `UnivModeVTotalSafeAll`!
2. **Minimal 3-Slot Residual Bundle (`SfSafeSnap3Slots`):**
   Contains ONLY the 3 in-flight Wave-E5/E6 leaves:
   - Slot 1 (`hTcCore`): `SfTcCoreTotalSafe` (`#65` / `SF-E5-TcTotalTerm`) + Mode-V split-body
     hook-step obligation parameterized by the **discharged** Plain-step oracle (`#65`) AND
     the **discharged** `lkTcAccelDispatch_modeV_total_safe` oracle (`#68` + Slot 3);
   - Slot 2 (`hLeaf`): `SfAddDeclLeafTotalSafe` (`#65` / `SF-E6-LeafTotalSafe`);
   - Slot 3 (`hProofGate`): `SfModeVCheckProofSafe` + `SfNativeBinCheckProofSafe` (Kissat
     `[bvSolveVerifiedBin]`, with `werr0 := 0#32` pinned from `#68` / `SF-E6-SafeAddIndGlue`).
3. **Direct Snap-Ins (`sfSnapPlainStepSafe_of_3slots`, `sfSnapModeVStepSafe_of_3slots`,
   `sfSnapKissatAccelCb_of_3slots`, & `UnivPolicyEnforceWpArena` Capstones):**
   Eliminates `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`, `hMvTcInit`, `hMvTcLoc`,
   `hSafePlainOut`, AND `hSafeMvOut` across BOTH `sfCanonΓ` and `sfCanonΓWithNb`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepTop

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
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVTotalSafeCb UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivSafeSnapPrepBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapPrepTop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain lkEnvAddDeclExtSpec lkSfCheckDeclHooksSpec

public section

/-! ## 1. Exact Target `SfDeclStepTotalSafe` Obligations (`Plain` & `Mode-V`) -/

/-- Exact Plain-mode per-declaration total-safety obligation (`rfl`-identical to
`hSafePlainIn`/`hSafePlainOut` in `UnivPolicyEnforceWpArena` and `UnivModeVTotalSafeAll`). -/
@[expose] def SfSnapPlainStepSafeHyp
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (rt : BitVec 64) : Prop :=
  SfDeclStepTotalSafe S_decl (fun _ => True) EnvInv TcInv bagEmpty rt 0#64
    sfPlainHookInv (fun _ => False)

/-- Exact Mode-V per-declaration total-safety obligation (`rfl`-identical to
`hSafeMvIn`/`hSafeMvOut` in `UnivPolicyEnforceWpArena` and `UnivModeVTotalSafeAll`). -/
@[expose] def SfSnapModeVStepSafeHyp
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (rt pCb pExec : BitVec 64) (mvBytes : List UInt8) : Prop :=
  ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    blk ≠ 0#64 → univDecodeModeVBlobPure mvBytes = some mvM →
    1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfDeclStepTotalSafe S_decl (fun _ => True) EnvInv TcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) rt (blk + 400#64)
      (lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
      (fun q => q = blk ∨ q = pins)

/-! ## 2. Minimal 3-Slot Residual Bundle (`SfSafeSnap3Slots`) -/

/-- **Slot 2 (`hLeaf`):** exact `#65` Layer-1 leaf total-safety contract
(`lk_expr_check_structural`, `lk_env_update_clean_single`, `lk_env_add_quot`) from
`SF-E6-LeafTotalSafe`. -/
abbrev SfSafeSnapLeafSlot (ro : RoState) (rt : BitVec 64) :=
  SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt

/-- **Tightened 2-Leaf Residual (`SfSafeSnapLeaf2Slot`, plugging merged `#76`!):**
discharges `lk_expr_check_structural` (`S_st`, `hStM`, `hStHas`, `hStSafe`) unconditionally from
merged `#76` (`sfCanonΓL1_has_expr_check_structural_safe`), leaving `lk_env_update_clean_single`
and `lk_env_add_quot`! -/
structure SfSafeSnapLeaf2Slot (Γ1 : Env) (rt : BitVec 64) where
  S_upd : Spec [i64, i64, i64, i64] [i32]
  S_quot : Spec [i64, i64, i64] [i32]
  hUpdM : SpecMono S_upd
  hQM : SpecMono S_quot
  hUpdHas : Γ1.Has "lk_env_update_clean_single" S_upd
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

/-- Construct full `SfSafeSnapLeafSlot` directly from `SfSafeSnapLeaf2Slot` by plugging merged
`#76` (`sfCanonΓL1_has_expr_check_structural_safe` + `lkExprCheckStructuralSafeSpec_mono`)! -/
@[expose] def SfSafeSnapLeaf2Slot.toLeafSlot {ro : RoState} {rt : BitVec 64}
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (l2 : SfSafeSnapLeaf2Slot (sfCanonΓL1 lkSfRtLiveMod ro) rt) : SfSafeSnapLeafSlot ro rt where
  S_st := lkExprCheckStructuralSafeSpec
  S_upd := l2.S_upd
  S_quot := l2.S_quot
  hStM := lkExprCheckStructuralSafeSpec_mono
  hUpdM := l2.hUpdM
  hQM := l2.hQM
  hStHas := sfCanonΓL1_has_expr_check_structural_safe ro hndRt
  hUpdHas := l2.hUpdHas
  hQuotHas := l2.hQuotHas
  hStSafe := fun he hm hQ =>
    ⟨_, _, _, _, he, hm, fun rc m' hm' =>
      hQ rc _ bagEmpty m' (LkDecodePreservesReach.refl _ _ _) (by rwa [bagAdd_empty_left])⟩
  hUpdSafe := l2.hUpdSafe
  hQuotSafe := l2.hQuotSafe

/-- **Slot 3 (`hProofGate`):** exact `#68` Mode-V CoreVM + Kissat (`[bvSolveVerifiedBin]`)
proof-gate total-safety obligations (with `werr0 := 0#32` pinned!) from `SF-E6-SafeAddIndGlue`. -/
structure SfSafeSnapProofGateSlot
    (Γmv Γnb : Env) (bins : List VerifiedNativeBin) (pExec rt : BitVec 64) where
  S_mvChkPrf : Spec [i64, i64, i64] [i32]
  hMvCpM : SpecMono S_mvChkPrf
  hMvChkPrfHas : Γmv.Has "lk_sf_mode_v_check_proof" S_mvChkPrf
  hMvProofSafe : ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    blk ≠ 0#64 → 1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfModeVBlobSafeMeta mvM →
    SfModeVCheckProofSafe S_mvChkPrf rt blk rsl ev roH pm cw cs pins np pExec pes mvM
  S_nbChkPrf : Spec [i64, i64, i64] [i32]
  hNbCpM : SpecMono S_nbChkPrf
  hNbChkPrfHas : Γnb.Has "lk_sf_nb_check_proof" S_nbChkPrf
  hNbProofSafe : ∀ (cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64),
    SfNativeBinCheckProofSafe bins S_nbChkPrf rt cbCtx blk pins np tbl
      trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs

/-- Discharged Plain-step framing oracle passed into the Mode-V hook-step transition (automatically
constructed from `#65`'s `sfDeclStepTotalSafe_plain_checkDeclHooks`!). -/
@[expose] def SfSnapPlainRunOracle
    (S_declPlain : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt envRaw stRaw declPtr : BitVec 64) (d : LkDecl) (restRoots : Bag) : Prop :=
  ∀ (st1 : DecodeSt) (envData1 : LkDecodeEnvData) (tcData1 : LkDecodeTcStateData)
    (hBag1 : Bag) (F_hook : Mem 64 → Prop) (m1 : Mem 64),
    UnivDeclStepTotalSafeBase.sfSafeEnvInv st1 envRaw envData1 →
    sfSnapTcInv st1 stRaw envRaw tcData1 →
    lkDecodeModel.denDecl st1 declPtr d →
    (lkDecodeModel.inv rt st1
        (bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd hBag1 restRoots))) ⋆
      envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆ F_hook) m1 →
    lkCps S_declPlain (rt, 0#64, stRaw, declPtr, 1#32, 0#64, ())
      (fun (_, ()) m2 =>
        ∃ (st2 : DecodeSt) (ex2 : Bag) (envData2 : LkDecodeEnvData)
          (tcData2 : LkDecodeTcStateData),
          LkDecodePreservesOn st1 st2 (bagAdd hBag1 restRoots)
            (fun q => q = envRaw ∨ q = stRaw ∨ ∀ mF, F_hook mF → q ∈ mF) ∧
          UnivDeclStepTotalSafeBase.sfSafeEnvInv st2 envRaw envData2 ∧
          sfSnapTcInv st2 stRaw envRaw tcData2 ∧
          (lkDecodeModel.inv rt st2
              (bagAdd ex2 (bagAdd envData2.bag (bagAdd tcData2.bag (bagAdd hBag1 restRoots)))) ⋆
            envData2.mem st2 envRaw ⋆ tcData2.mem st2 stRaw rt 0#64 envRaw ⋆ F_hook) m2) m1

/-- Discharged Mode-V `lk_tc_accel_dispatch` oracle passed into the Mode-V hook-step transition
(automatically constructed from `#68`'s `lkTcAccelDispatch_modeV_total_safe` +
`lkSfModeVCb_satisfies_accelCbTotalSafe` + Slot 3 `hProofGate`!). -/
@[expose] def SfSnapModeVAccelOracle
    (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env) (ro : RoState)
    (rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) : Prop :=
  ∀ (tc e stPtr envP fuel0 hits misses rej curE1 curE2 curNm : BitVec 64)
    (inHook wpMode curErr curPad : BitVec 32)
    (envData : LkDecodeEnvData) (st : DecodeSt) (roots hBag : Bag)
    (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    rt ≠ 0#64 → blk + 296#64 ≠ 0#64 →
    SfModeVRootsIn rsl ev roH pm cw cs pes roots →
    (envP ≠ 0#64 → UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData) →
    (e ≠ 0#64 → isTaggedScalar e = false →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE) ∧
        0 < roots e) →
    (lkDecodeModel.inv rt st
        (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) (blk + 400#64) ⋆
      (if envP = 0#64 then emp else envData.mem st envP) ⋆
      (if blk + 400#64 = 0#64 then emp
       else lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) inHook wpMode hits misses rej ⋆
            lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
              pes mvM st hBag) ⋆ F) m →
    (∀ (res : BitVec 64) (hits' misses' rej' : BitVec 64) (curErr' : BitVec 32)
       (envData' : LkDecodeEnvData) (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        envData'.bag = envData.bag) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) (blk + 400#64) ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        (if blk + 400#64 = 0#64 then emp
         else lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) inHook wpMode hits' misses' rej' ⋆
              lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
                pes mvM st' hBag') ⋆ F) m' →
      Q (res, ()) m') →
    lkCps (lkTcAccelDispatchSpec (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
      (tc, e, ()) Q m

/-- **Slot 1 (`hTcCore`):** `#65`'s `SfTcCoreTotalSafe` (sufficient alone for ALL 7 decls in Plain
mode!) plus the Mode-V split-body hook-step obligation parameterized by BOTH discharged oracles
(`SfSnapPlainRunOracle` from `#65` and `SfSnapModeVAccelOracle` from `#68` + Slot 3)! -/
structure SfSafeSnapTcCoreSlot
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (ra : SfSnapRoAddrs ro) (rt : BitVec 64)
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]) where
  plain : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt
  hModeVHook : ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    blk ≠ 0#64 → 1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfModeVBlobSafeMeta mvM →
    SfSnapModeVAccelOracle L1Mod L2PlainMod semL2Plain ro rt blk rsl ev roH pm cw cs pins np
      ra.pCb ra.pExec pes mvM →
    ∀ (envRaw stRaw declPtr : BitVec 64) (d : LkDecl) (st : DecodeSt)
      (restRoots hBag : Bag) (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (hits misses rej : BitVec 64) (F_frame : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d →
      sfSnapEnvInv st envRaw envData → sfSnapTcInv st stRaw envRaw tcData →
      SfModeVRootsIn rsl ev roH pm cw cs pes restRoots →
      lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM
          st hBag ⋆
        lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
        F_frame) m →
      SfSnapPlainRunOracle S_decl rt envRaw stRaw declPtr d restRoots →
      lkCps S_decl
        (rt, 0#64, stRaw, declPtr, 1#32, blk + 400#64, ())
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag) (envData' : LkDecodeEnvData)
            (tcData' : LkDecodeTcStateData) (hits' misses' rej' : BitVec 64),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ (q = blk ∨ q = pins) ∨
                ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSnapEnvInv st' envRaw envData' ∧ sfSnapTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv rt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
              lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec
                pes mvM st' hBag' ⋆
              lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits' misses' rej' ⋆
              F_frame) m') m

/-- **Minimal 3-Slot Residual Bundle Core (`SfSafeSnap3SlotsCore`):**
holds ONLY the 3 in-flight Wave-E5/E6 leaves (`hLeaf`, `hTcCore`, `hProofGate`), parameterized by
abstract environments `(Γ1, Γmv, Γnb, S_declOf, bins)` for instant kernel checking. -/
structure SfSafeSnap3SlotsCore
    (Γ1 Γmv Γnb : Env)
    (S_declOf : Spec [i64, i64] [i32] → Spec [i64, i64, i64, i64] [i32] →
      Spec [i64, i64, i64] [i32] → Spec [i64, i64, i64, i64, i32, i64] [i32])
    (bins : List VerifiedNativeBin)
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (ra : SfSnapRoAddrs ro) (rt : BitVec 64) where
  hLeaf : SfAddDeclLeafTotalSafe Γ1 rt
  hTcCore : SfSafeSnapTcCoreSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt
    (S_declOf hLeaf.S_st hLeaf.S_upd hLeaf.S_quot)
  hProofGate : SfSafeSnapProofGateSlot Γmv Γnb bins ra.pExec rt

/-- **Minimal 3-Slot Residual Bundle (`SfSafeSnap3Slots`):**
canonical instantiation of `SfSafeSnap3SlotsCore` on `sfCanonΓL1 lkSfRtLiveMod ro`,
`sf3bAdCode ...`, real Mode-V `lk_sf_mode_v_check_proof`, and Kissat `[bvSolveVerifiedBin]`! -/
abbrev SfSafeSnap3Slots
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (ra : SfSnapRoAddrs ro) (rt : BitVec 64) :=
  SfSafeSnap3SlotsCore
    (sfCanonΓL1 lkSfRtLiveMod ro)
    (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof])
    (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates)
    (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    [bvSolveVerifiedBin]
    L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt

/-- Shorthand for the compiled `lk_sf_check_decl_hooks` spec determined by `slots.hLeaf`. -/
abbrev SfSafeSnap3Slots.declSpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {ra : SfSnapRoAddrs ro}
    {rt : BitVec 64}
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    slots.hLeaf.S_st slots.hLeaf.S_upd slots.hLeaf.S_quot

/-! ## 3. Headline 3-Slot Snap Theorems (`Plain`, `Mode-V`, `Kissat`, & Arena Capstones) -/

/-- **Headline Plain-Mode 3-Slot Snap (`sfSnapPlainStepSafe_of_3slots`):**
discharges `SfSnapPlainStepSafeHyp` directly on `sfCheckDeclHooksInSpec ro (sf3bAdCode ...)` over
`UnivDeclStepTotalSafeBase.sfSafeEnvInv` + `sfSnapTcInv` (covering ALL 7 declaration kinds, OOM
rollbacks, and arbitrary `rm.delCap ≥ 0` via `#65`!) using ONLY `slots.hTcCore.plain` and
`slots.hLeaf`! -/
theorem sfSnapPlainStepSafe_of_3slots {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt) :
    SfSnapPlainStepSafeHyp slots.declSpec UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfDeclStepTotalSafe_plain_to_snapTc
    (sfCheckDeclHooksInSpec_mono slots.hLeaf.hStM slots.hLeaf.hUpdM slots.hLeaf.hQM)
    (sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      ra.ad ra.ind slots.hTcCore.plain slots.hLeaf)

/-- Plain-mode 3-slot snap directly onto `#65`'s exact `sfSafeEnvInv` + `sfSafeTcInv`. -/
theorem sfSnapPlainStepSafe_stepInv_of_3slots {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt) :
    SfSnapPlainStepSafeHyp slots.declSpec UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSafeTcInv rt :=
  sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    ra.ad ra.ind slots.hTcCore.plain slots.hLeaf

/-- Plain-mode 3-slot snap weakened onto full `sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapPlainStepSafe_sfAdCodeSpec_of_3slots {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt) :
    SfSnapPlainStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        slots.hLeaf.S_st slots.hLeaf.S_upd slots.hLeaf.S_quot)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfDeclStepTotalSafe_weaken_spec
    (fun _ _ _ _ h => sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec deps modeV ro
      slots.hLeaf.hStM slots.hLeaf.hUpdM slots.hLeaf.hQM h)
    (fun _ h => h)
    (sfSnapPlainStepSafe_of_3slots deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra slots)

/-- Extract the wired `SfSnapModeVAccelOracle` on `sfCanonΨ1b ... true ro` directly from
`slots.hProofGate` via `#68`'s `lkTcAccelDispatch_modeV_total_safe` +
`lkSfModeVCb_satisfies_accelCbTotalSafe`! -/
theorem sfSnapModeVAccelOracle_of_3slots {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro) {rt blk rsl ev roH pm cw cs pins np : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt)
    (hblk : blk ≠ 0#64) (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256)
    (hpins : pins ≠ 0#64) (hpes : pes.length = np.toNat) (hMvMeta : SfModeVBlobSafeMeta mvM) :
    SfSnapModeVAccelOracle L1Mod L2PlainMod semL2Plain ro rt blk rsl ev roH pm cw cs pins np
      ra.pCb ra.pExec pes mvM := by
  intro tc e stPtr envP fuel0 hits misses rej curE1 curE2 curNm inHook wpMode curErr curPad
    envData st roots hBag F m Q hrt0 hCtxNz hMvRoots hEnvSafe hE hm hOut
  exact sfModeV_accelDispatch_on_Ψ1b deps ro hL1Le hndRt ra slots.hProofGate.hMvCpM
    slots.hProofGate.hMvChkPrfHas hrt0 hblk hCtxNz hMvMeta hMvRoots hEnvSafe hE
    (slots.hProofGate.hMvProofSafe blk rsl ev roH pm cw cs pins np pes mvM hblk hnp1 hnpLe
      hpins hpes hMvMeta) hm hOut

/-- **Headline Mode-V 3-Slot Snap (`sfSnapModeVStepSafe_of_3slots`):**
discharges `SfSnapModeVStepSafeHyp` directly on `sfCheckDeclHooksInSpec ro (sf3bAdCode ...)` over
unified `sfSnapEnvInv` + `sfSnapTcInv` + `lkDecodeModeVBlkInv sfSafeMvTcInv` — wiring `#65`'s
Plain `SfSnapPlainRunOracle` + `#68`'s `lkDecodeModeVBlkInv_iff_body_sep_hooks` + `#68`'s
`lkTcAccelDispatch_modeV_total_safe` + `#68`'s `lkSfModeVCb_satisfies_accelCbTotalSafe`! -/
theorem sfSnapModeVStepSafe_of_3slots {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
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
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt) :
    SfSnapModeVStepSafeHyp slots.declSpec sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
      rt ra.pCb ra.pExec mvBytes := by
  intro blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes
  have hMvMeta := hMvMetaAll mvM hMvDec
  have hPlain := sfSnapPlainStepSafe_of_3slots deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra slots
  have hDeclM := sfCheckDeclHooksInSpec_mono (ro := ro)
    (Ψ := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    slots.hLeaf.hStM slots.hLeaf.hUpdM slots.hLeaf.hQM
  have hAccel := sfSnapModeVAccelOracle_of_3slots (rsl := rsl) (ev := ev) (roH := roH) (pm := pm)
    (cw := cw) (cs := cs) deps modeV ro hL1Le hndRt ra slots hblk hnp1 hnpLe hpins hpes hMvMeta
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
  have hPlainRun : SfSnapPlainRunOracle slots.declSpec rt envRaw stRaw declPtr d restRoots := by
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
  have hRes := slots.hTcCore.hModeVHook blk rsl ev roH pm cw cs pins np pes mvM hblk hnp1 hnpLe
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

/-- Mode-V 3-slot snap weakened directly onto `sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapModeVStepSafe_sfAdCodeSpec_of_3slots {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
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
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt) :
    SfSnapModeVStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        slots.hLeaf.S_st slots.hLeaf.S_upd slots.hLeaf.S_quot)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mvBytes :=
  fun blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes =>
    sfDeclStepTotalSafe_weaken_spec
      (fun _ _ _ _ h => sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec deps modeV ro
        slots.hLeaf.hStM slots.hLeaf.hUpdM slots.hLeaf.hQM h)
      (fun _ h => h)
      (sfSnapModeVStepSafe_of_3slots deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra hMvMetaAll
        slots blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes)

/-- Extract Kissat (`[bvSolveVerifiedBin]`) `SfModeVAccelCbTotalSafe` directly from `slots` on
`sfModeVAndNbCodeSpec ... [bvSolveVerifiedBin] ro` (`werr0 := 0#32`, `0` `hpoly` hyps!). -/
theorem sfSnapKissatAccelCb_of_3slots {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro) {pNbCb : BitVec 64}
    (hNbCb : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt) :
    SfModeVAccelCbTotalSafe
      (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r [bvSolveVerifiedBin]) ro)
      rt pNbCb cbCtx
      (SfNativeBinCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
        u64H pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) :=
  sfKissat_nativeBinCb_accelCb_on_withNb deps ro hL1Le hndRt hNbCb
    slots.hProofGate.hNbCpM slots.hProofGate.hNbChkPrfHas
    (slots.hProofGate.hNbProofSafe cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H pes mvM
      rsl ev roH pm cw cs)

/-- **Direct `UnivPolicyEnforceWpArena` Mode-V + Plain `hbody` Capstone from `SfSafeSnap3Slots`:**
discharges `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`, `hMvTcInit`, `hMvTcLoc`, `hSafePlainOut`,
AND `hSafeMvOut` simultaneously (case-splitting `(inBufs[1]!).1 = 0#64` so Plain needs ZERO depth
side-conditions while Mode-V carries full unified `sfSnapEnvInv` + `sfSnapTcInv` + `sfSafeMvTcInv`!)
-/
theorem lk_sf_check_arena_native_modeV_hbody_snap3Slots_domChecked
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
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn slots.declSpec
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
    slots.hLeaf.hStM slots.hLeaf.hUpdM slots.hLeaf.hQM
  have hDeclOut := sf3b_has_checkDeclHooksInSpec deps modeV ro hL1Le hndRt
    slots.hLeaf.hStM slots.hLeaf.hUpdM slots.hLeaf.hQM
    slots.hLeaf.hStHas slots.hLeaf.hUpdHas slots.hLeaf.hQuotHas
  by_cases hmv0 : (inBufs[1]!).1 = 0#64
  · exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked
      (MvTcInv := sfSafeMvTcInv) deps api hL2Sub
      modeV ro hL1Le hndRt (by omega) (by omega) hInM hOutM hDeclOut hDom hin hscr hnwi
      (fun _ => ra.hCb) (fun _ => ra.hExec) hm hStep
      UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty sfSnapTcInv_init
      (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
      hSafePlainIn
      (fun _ => sfSnapPlainStepSafe_of_3slots deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra slots)
      (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
  · exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked deps api hL2Sub
      modeV ro hL1Le hndRt (by omega) (by omega) hInM hOutM hDeclOut hDom hin hscr hnwi
      (fun _ => ra.hCb) (fun _ => ra.hExec) hm hStep
      sfSnapEnvInv_empty sfSnapTcInv_init
      (fun _ => sfSafeMvTcInv_init) (fun _ blk hblk => sfSafeMvTcInv_mvLocal _ blk hblk)
      (fun hz => absurd hz hmv0) (fun hz => absurd hz hmv0)
      hSafeMvIn
      (fun hne => sfSnapModeVStepSafe_of_3slots deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra
        (hMvMetaAll hne) slots)

/-- **Pass-2 NativeBin (`sfCanonΓWithNb`) Mode-V + Plain `hbody` Capstone from `SfSafeSnap3Slots`!**
-/
theorem lk_sf_check_arena_native_modeV_hbody_snap3Slots_withNb_domChecked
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
    (slots : SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro ra (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn slots.declSpec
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
    (lk_sf_check_arena_native_modeV_hbody_snap3Slots_domChecked deps api hL2Sub true ro hL1Le
      hndRt hfl hsc ra slots hInM hDom hin hscr hnwi hMvMetaAll hm hStep hSafePlainIn hSafeMvIn)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 SfSnapPlainStepSafeHyp
#assert_std3 SfSnapModeVStepSafeHyp
#assert_std3 SfSafeSnapLeafSlot
#assert_std3 SfSafeSnapLeaf2Slot
#assert_std3 SfSafeSnapLeaf2Slot.toLeafSlot
#assert_std3 SfSafeSnapProofGateSlot
#assert_std3 SfSnapPlainRunOracle
#assert_std3 SfSnapModeVAccelOracle
#assert_std3 SfSafeSnapTcCoreSlot
#assert_std3 SfSafeSnap3SlotsCore
#assert_std3 SfSafeSnap3Slots
#assert_std3 SfSafeSnap3Slots.declSpec
#assert_std3 sfSnapPlainStepSafe_of_3slots
#assert_std3 sfSnapPlainStepSafe_stepInv_of_3slots
#assert_std3 sfSnapPlainStepSafe_sfAdCodeSpec_of_3slots
#assert_std3 sfSnapModeVAccelOracle_of_3slots
#assert_std3 sfSnapModeVStepSafe_of_3slots
#assert_std3 sfSnapModeVStepSafe_sfAdCodeSpec_of_3slots
#assert_std3 sfSnapKissatAccelCb_of_3slots
#assert_std3 lk_sf_check_arena_native_modeV_hbody_snap3Slots_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_snap3Slots_withNb_domChecked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepTop
