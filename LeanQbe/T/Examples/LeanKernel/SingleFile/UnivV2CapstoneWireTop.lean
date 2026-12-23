/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Arch-Free Unified Driver, Gates & `SimpleInductV2` Composition
(`SingleFile/UnivV2CapstoneWireTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Unified Arch-Free `ArenaSpecLiftNoWrap` Wiring
   (`lk_sf_v2_capstone_wire_arenaSpecLiftNoWrap_dom`):**
   plugs ALL `18` `sfV2RoFramedGateEnv_has_all` obligations (BOTH MR 132 gates, ALL `5`
   `lkSfV2RoDisjSpec` driver callees including baked-in `.rodata` `lk_sf_decode_mode_v_blob`, ALL
   `8` non-`RoDisj` driver helpers, AND ALL `3` MR 106 non-inductive leaf specs), ALL `4` Env/TC
   init & Mode-V locality invariants (`sfSafeEnvInv_empty`, `sfSafeTcInv_init`,
   `sfSafeTcInv_mvInit`, `sfSafeTcInv_mvLocal`), AND MR 132 gate total-safety wiring
   (`lkSfV2CheckDeclHooks_total_safe_of_addDecl` + `lkSfV2ModeVBlkInv_preservesRoots{,Except}`)
   directly into `UnivV2DriverWpTop.lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap_dom`!
2. **Unified Arch-Free Gates + `SimpleInductV2` + Driver Theorem
   (`lk_sf_v2_capstone_wire_gates_and_ind`):**
   jointly composes `lk_sf_v2_capstone_wire_arenaSpecLiftNoWrap_dom`,
   `lk_sf_v2_check_decl_hooks_wp_of_gates`, and `lk_sf_v2_ad_add_inductive_wired_total_safe`
   (`57/86` `v2SimpleIndL12ExternsOk` discharged from real L1/L2 compiled C0 WPs!), exposing ONLY
   the exact remaining cross-track bridges honestly as plain theorem parameters.
3. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`) Witness
   (`lk_sf_v2_capstone_wire_top_zero_hyp`):**
   verifies that ALL arch-free wired pillars (`sfV2RoFramedGateEnv_has_all`,
   `sfCanonΓL1_has_4_roDisj`, `lkDeclStd3GateOk_to_sfSupportedDecl`,
   `lkDeclStd3GateOk_to_std3DeclPolicy`, `sfSafeEnvInv_empty`, `sfSafeTcInv_init`,
   `sfSafeTcInv_mvInit`, `sfSafeTcInv_mvLocal`, `v2CtorValSetUnsafeSpec_shared_store_false`,
   `v2_envContains_of_local`, `v2_envFindRt_of_local`, `v2_tcDestroy_of_fullExt`, and concrete
   `lk_sf_v2_driver_wp_zero_hyp_witness`) compose cleanly with `0` hypotheses (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Kernel KernelV2 Wp Wp2 KissatWitness NativeBinCb NativeBinWpCore NativeBinMulti
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivSingleFileTcBase UnivSingleFileDeclLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivTcCicEnvWpBase (lkSfEnvFindRtLocalSpec)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivMpzBoundLeLvlGeq (lkLevelIsGeqLeSpec)
open UnivMpzBoundLeInstCore (lkExprInstantiate1LeSpec)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop UnivV2DriverWpWitness
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeAddIndBase
open UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireGates UnivV2CapstoneWireIndBase UnivV2CapstoneWireInd
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireTop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfV2RoFramedL1 sfV2RoFramedGateEnv

public section

/-! ## 1. Arch-Free Unified Driver + Gates + MR 106/132 `ArenaSpecLiftNoWrap` Wiring -/

/-- **Unified Arch-Free `ArenaSpecLiftNoWrap` Capstone Wiring:**
discharges ALL `18` `sfV2RoFramedGateEnv_has_all` Layer-1/MR 132/MR 106/`RoDisj` obligations,
ALL `4` Env/TC/Mode-V invariants (`sfSafeEnvInv_empty`, `sfSafeTcInv_init`, `sfSafeTcInv_mvInit`,
`sfSafeTcInv_mvLocal`), AND BOTH MR 132 total-safety gates
(`lkSfV2CheckDeclHooks_total_safe_of_addDecl` + `lkSfV2ModeVBlkInv_preservesRoots{,Except}`)
directly into `lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap_dom`! -/
theorem lk_sf_v2_capstone_wire_arenaSpecLiftNoWrap_dom
    (ro : RoState) (Γ : Env) (Ψ Ψ_ad : CodeSpecEnv)
    {S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {entries : List NativeBinTableEntry}
    {pCb pExec pChk pES pIP pDE pAI : BitVec 64}
    {slabLen maxArena : Nat}
    (hOutM : SpecMono S_declOut)
    (hGateLe : Env.le (sfV2RoFramedGateEnv ro Ψ) Γ)
    (hStInit : Γ.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hTblPtr : Γ.Has "lk_sf_v2_native_bin_table_ptr" (lkSfV2NativeBinTablePtrRoSpec ro))
    (hTblCnt : Γ.Has "lk_sf_v2_native_bin_table_count" (lkSfV2NativeBinTableCountRoSpec ro))
    (hMvLen : Γ.Has "lk_sf_v2_builtin_mv_len" (lkSfV2BuiltinMvLenRoSpec ro))
    (hMvPtr : Γ.Has "lk_sf_v2_builtin_mv_ptr" (lkSfV2BuiltinMvPtrRoSpec ro))
    (hDeclOut : Γ.Has "lk_sf_v2_check_decl_hooks" S_declOut)
    (hDeclsH : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decls_hooks.body xs m Q X →
      Γ "lk_sf_v2_check_decls_hooks" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hFileFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_from_empty.body xs m Q X →
      Γ "lk_sf_v2_check_file_from_empty" [i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hModeVFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_mode_v_with_jit.body xs m Q X →
      Γ "lk_sf_v2_check_file_mode_v_with_jit" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hRunFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_run_arena_decoded.body xs m Q X →
      Γ "lk_sf_v2_run_arena_decoded" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hArenaFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body xs m Q (fun _ _ _ _ => False) →
      Γ "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
    (hEntLe : entries.length ≤ 1024)
    (hMvPtrNe : ∀ p, ro.addr "lk_sf_v2_builtin_mv_bytes" = some p → p ≠ 0#64)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hAdOps : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hSlabFit : slabLen < 2 ^ 64)
    (hArenaFit : maxArena < 2 ^ 64)
    (hAddDeclMvSafe : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
      ro.addr "lk_sf_native_bin_table" = some nbTbl →
      blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
      1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
      ∀ (envRaw stRaw declPtr ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat) (d : LkDecl)
        (st : DecodeSt) (restRoots hBag : Bag)
        (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
        (F_frame : Mem 64 → Prop) (m : Mem 64),
        slabPtr ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d →
        sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw tcData →
        (∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw cs pes q → 0 < restRoots q) →
        lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
        lkDecodeModel.rawLive st ctxRaw 40 cCap →
        lkDecodeModel.rawLive st opsRaw 56 oCap →
        ctxRaw ≠ opsRaw →
        (lkDecodeModel.inv slabPtr st
            (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
          envData.mem st envRaw ⋆ tcData.mem st stRaw slabPtr 0#64 envRaw ⋆
          lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM st hBag ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
          lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m →
        lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
          (slabPtr, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) (fun (_rc, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag)
            (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
            (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
            (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
                q = blk ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv slabPtr st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw slabPtr 0#64 envRaw ⋆
              lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
                (BitVec.ofNat 64 entries.length) pCb pExec pes mvM st' hBag' ⋆
              lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
              lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
              lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m') m)
    (hStepMvSoundAll : ∀ (slabPtr blk envRaw stRaw declsPtr : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        S_declOut slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64)) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post
      (Func.wpRoInd ro Γ Ψ lk_sf_v2_check_single_file_std3.body) := by
  have hAll := sfV2RoFramedGateEnv_has_all ro Ψ
  have liftG : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfV2RoFramedGateEnv ro Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => hGateLe _ _ _ xs m Q X (h xs m Q X hs)
  have hAdM : SpecMono (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
      lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) :=
    lkEnvAddDeclExtSpec_mono Ψ_ad lkExprCheckStructuralSafeSpec_mono
      lkEnvUpdateCleanSingleSafeSpec_mono lkEnvAddQuotSafeSpec_mono
  have hInM : SpecMono (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec
      lkSfV2CheckStd3DeclSpec c0MheapMallocSpec c0MheapFreeSpec
      (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) :=
    lkSfV2CheckDeclHooksSpec_mono lkSfV2DeclDepthNoMDataSpec_mono lkSfV2CheckStd3DeclSpec_mono
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
  exact lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap_dom ro Γ Ψ
    (EnvInv := sfSafeEnvInv) (TcInv := sfSafeTcInv) (MvTcInv := sfSafeTcInv)
    (DeclPre := fun _ => True)
    hInM hOutM
    (liftG hAll.2.2.2.2.2.2.2.1)
    (liftG hAll.2.2.2.2.2.2.2.2.1)
    (liftG hAll.2.2.2.2.2.2.2.2.2.1)
    (liftG hAll.2.2.2.2.2.2.2.2.2.2.1)
    sfSafeEnvInv_empty sfSafeTcInv_init hStInit hStDest hHkInit hTblPtr hTblCnt
    (liftG hAll.2.2.1)
    (liftG hAll.2.2.2.1)
    (liftG hAll.2.2.2.2.2.2.2.2.2.2.2.1)
    (liftG hAll.2.2.2.2.1)
    hRunFn
    (liftG hAll.2.2.2.2.2.1)
    (liftG hAll.2.2.2.2.2.2.1)
    (liftG hAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (liftG hAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hDeclOut hDeclsH hFileFn hModeVFn hconf hEntLe hMvPtrNe hMvLen hMvPtr hArenaFn hCb hEx
    sfSafeTcInv_mvInit hSlabFit
    (liftG hAll.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun _ _ _ _ _ => trivial)
    (fun slabPtr blk _ => sfSafeTcInv_mvLocal slabPtr blk)
    (fun slabPtr nbTbl blk rsl ev roH pm cw cs pins np pes mvM hTbl hblk hMv hnp1 hnp2 hpins
        hplen =>
      lkSfV2CheckDeclHooks_total_safe_of_addDecl hAdM hAdOps
        (fun _ hInv hpr hden => lkSfV2ModeVBlkInv_preservesRoots hInv hpr hden)
        (fun _ hInv hpr hnm hden => lkSfV2ModeVBlkInv_preservesRootsExcept hInv hpr hnm hden)
        (hAddDeclMvSafe slabPtr nbTbl blk rsl ev roH pm cw cs pins np pes mvM
          hTbl hblk hMv hnp1 hnp2 hpins hplen))
    hStepMvSoundAll hArenaFit

/-! ## 2. Joint Arch-Free Driver + Gates + `SimpleInductV2` Composition -/

/-- **Joint Arch-Free Capstone Wiring Theorem (`lk_sf_v2_capstone_wire_gates_and_ind`):**
simultaneously composes:
1. `lk_sf_v2_capstone_wire_arenaSpecLiftNoWrap_dom` (driver + MR 132 gates + MR 106 leaves +
   all `5` `RoDisj` + `sfSafeEnvInv`/`sfSafeTcInv`),
2. `lk_sf_v2_check_decl_hooks_wp_of_gates` (compiled `lk_sf_v2_check_decl_hooks.body` WP), and
3. `lk_sf_v2_ad_add_inductive_wired_total_safe` (MR 159 `SimpleInductV2` with `57/86`
   `v2SimpleIndL12ExternsOk` discharged from compiled L1/L2 C0 WPs!). -/
theorem lk_sf_v2_capstone_wire_gates_and_ind
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Γ Γ₀ : Env) (Ψ Ψ_ad Ψ_ind : CodeSpecEnv) (rt pool : BitVec 64)
    {S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {entries : List NativeBinTableEntry}
    {pCb pExec pChk pES pIP pDE pAI : BitVec 64}
    {slabLen maxArena : Nat}
    (hOutM : SpecMono S_declOut)
    (hGateLe : Env.le (sfV2RoFramedGateEnv ro Ψ) Γ)
    (hAd : Γ.Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
    (hStInit : Γ.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hTblPtr : Γ.Has "lk_sf_v2_native_bin_table_ptr" (lkSfV2NativeBinTablePtrRoSpec ro))
    (hTblCnt : Γ.Has "lk_sf_v2_native_bin_table_count" (lkSfV2NativeBinTableCountRoSpec ro))
    (hMvLen : Γ.Has "lk_sf_v2_builtin_mv_len" (lkSfV2BuiltinMvLenRoSpec ro))
    (hMvPtr : Γ.Has "lk_sf_v2_builtin_mv_ptr" (lkSfV2BuiltinMvPtrRoSpec ro))
    (hDeclOut : Γ.Has "lk_sf_v2_check_decl_hooks" S_declOut)
    (hDeclsH : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decls_hooks.body xs m Q X →
      Γ "lk_sf_v2_check_decls_hooks" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hFileFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_from_empty.body xs m Q X →
      Γ "lk_sf_v2_check_file_from_empty" [i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hModeVFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_mode_v_with_jit.body xs m Q X →
      Γ "lk_sf_v2_check_file_mode_v_with_jit" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hRunFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_run_arena_decoded.body xs m Q X →
      Γ "lk_sf_v2_run_arena_decoded" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hArenaFn : ∀ xs m Q X,
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body xs m Q (fun _ _ _ _ => False) →
      Γ "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
    (hEntLe : entries.length ≤ 1024)
    (hMvPtrNe : ∀ p, ro.addr "lk_sf_v2_builtin_mv_bytes" = some p → p ≠ 0#64)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hAdOps : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hSlabFit : slabLen < 2 ^ 64)
    (hArenaFit : maxArena < 2 ^ 64)
    (hAddDeclMvSafe : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
      ro.addr "lk_sf_native_bin_table" = some nbTbl →
      blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
      1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
      ∀ (envRaw stRaw declPtr ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat) (d : LkDecl)
        (st : DecodeSt) (restRoots hBag : Bag)
        (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
        (F_frame : Mem 64 → Prop) (m : Mem 64),
        slabPtr ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d →
        sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw tcData →
        (∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw cs pes q → 0 < restRoots q) →
        lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
        lkDecodeModel.rawLive st ctxRaw 40 cCap →
        lkDecodeModel.rawLive st opsRaw 56 oCap →
        ctxRaw ≠ opsRaw →
        (lkDecodeModel.inv slabPtr st
            (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
          envData.mem st envRaw ⋆ tcData.mem st stRaw slabPtr 0#64 envRaw ⋆
          lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM st hBag ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
          lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m →
        lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
          (slabPtr, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) (fun (_rc, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag)
            (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
            (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
            (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
                q = blk ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv slabPtr st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw slabPtr 0#64 envRaw ⋆
              lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
                (BitVec.ofNat 64 entries.length) pCb pExec pes mvM st' hBag' ⋆
              lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
              lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
              lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m') m)
    (hStepMvSoundAll : ∀ (slabPtr blk envRaw stRaw declsPtr : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        S_declOut slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_ind) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hExit : v2Mr128CacheExitBridge rt pool)
    (hAppAft : Γ₀.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAppIdx : Γ₀.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hRepPfx : Γ₀.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkRecNm : Γ₀.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hLvlMkP : Γ₀.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLp2Lvl : Γ₀.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hChkStr : Γ₀.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hInfImp : Γ₀.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hMkPi : Γ₀.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkLam : Γ₀.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hNgInit : Γ₀.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCvalMk : Γ₀.Has "lk_cval_mk" v2CvalMkSpec)
    (hAxMk : Γ₀.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hIndMk : Γ₀.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hIndFin : Γ₀.Has "lk_induct_val_finish" v2InductValFinishSpec)
    (hCtorMk : Γ₀.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hCtorUns : Γ₀.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec)
    (hRuleMk : Γ₀.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hRecMk : Γ₀.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRecFin : Γ₀.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiAx : Γ₀.Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo))
    (hCiInd : Γ₀.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hCiCtor : Γ₀.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hCiRec : Γ₀.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hEnvEr : Γ₀.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCln : Γ₀.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post
      (Func.wpRoInd ro Γ Ψ lk_sf_v2_check_single_file_std3.body) ∧
    (∀ xs m Q X,
      lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decl_hooks.body xs m Q X) ∧
    (sfV2SimpleIndEnv ro Ψ_ind (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  ⟨lk_sf_v2_capstone_wire_arenaSpecLiftNoWrap_dom ro Γ Ψ Ψ_ad hOutM hGateLe hStInit hStDest
      hHkInit hTblPtr hTblCnt hMvLen hMvPtr hDeclOut hDeclsH hFileFn hModeVFn hRunFn hArenaFn
      hconf hEntLe hMvPtrNe hCb hEx hAdOps hSlabFit hArenaFit hAddDeclMvSafe hStepMvSoundAll,
    lk_sf_v2_check_decl_hooks_wp_of_gates ro Γ Ψ Ψ_ad hGateLe hAd,
    lk_sf_v2_ad_add_inductive_wired_total_safe api ro Ψ_ind rt pool hΓ₀ hL1 hnd hB hExit
      hAppAft hAppIdx hRepPfx hMkRecNm hLvlMkP hLp2Lvl hChkStr hInfImp hMkCd hMkPi hMkLam
      hNgInit hCvalMk hAxMk hIndMk hIndFin hCtorMk hCtorUns hRuleMk hRecMk hRecFin hCiAx hCiInd
      hCiCtor hCiRec hEnvAdd hEnvEr hEnvCln hTcClrC⟩

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) Master Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`)
Arch-Free Capstone Wiring Witness (`0` ISA imports, `<= std3`, `0` new open structures):**
jointly certifies ALL arch-free wired components on concrete `v2WitRo` & `v2WitMemSf`:
1. All `18` MR 132 + `5 RoDisj` + `11` leaf specs in `sfV2RoFramedGateEnv v2WitRo v2WitPsi`;
2. All `4` mutable `RoDisj` driver callees directly inside `sfCanonΓL1 lkSfRtLiveMod v2WitRo`;
3. Concrete MR 132 `LkDeclStd3GateOk → SfSupportedDecl` & `Std3DeclPolicy` soundness;
4. Concrete `sfSafeEnvInv_empty` + `sfSafeTcInv_mvLocal` + `v2CtorValSetUnsafeSpec` refutation;
5. Exact-RC `v2HeapInv` L1/L2 adapters (`v2_envContains_of_local`, `v2_envFindRt_of_local`,
   `v2_tcDestroy_of_fullExt`, `v2_listCons_of_ext`, `v2_levelIsGeq_of_le`, `v2_exprInst1_of_le`,
   `v2_exprEqv_of_heap`);
6. End-to-end concrete `Func.wpRoInd v2WitRo v2WitEnv v2WitPsi lk_sf_v2_check_single_file_std3.body`
   via `lk_sf_v2_driver_wp_zero_hyp_witness`! -/
theorem lk_sf_v2_capstone_wire_top_zero_hyp :
    ((sfV2RoFramedGateEnv v2WitRo v2WitPsi).Has "lk_sf_v2_decl_depth_no_mdata"
        lkSfV2DeclDepthNoMDataSpec ∧
     (sfV2RoFramedGateEnv v2WitRo v2WitPsi).Has "lk_sf_v2_check_std3_decl"
        lkSfV2CheckStd3DeclSpec ∧
     (sfV2RoFramedGateEnv v2WitRo v2WitPsi).Has "lk_sf_decode_mode_v_blob"
        (lkSfV2RoDisjSpec v2WitRo.mem (univDecodeModeVBlobRoSpec v2WitRo lkDecodeModel)) ∧
     (sfV2RoFramedGateEnv v2WitRo v2WitPsi).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_rt_init"
        (lkSfV2RoDisjSpec v2WitRo.mem lkRtInitSpec) ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_sf_decode_file"
        (lkSfV2RoDisjSpec v2WitRo.mem (univDecodeFileSpec lkDecodeModel))) ∧
    (sfSafeEnvInv (LkHeapMap.empty, AllocMap.empty) 0x1000#64 LkDecodeEnvData.empty ∧
     SfMvTcInvLocal 0x2000#64 0x3000#64 sfSafeTcInv ∧
     (∀ H envD d, LkDeclStd3GateOk H envD d → SfSupportedDecl d)) ∧
    ((∀ {xs m Q X}, v2EnvContainsSpec xs m Q X → lkSfEnvContainsLocalSpec xs m Q X) ∧
     (∀ {xs m Q X}, v2EnvFindRtSpec xs m Q X → lkSfEnvFindRtLocalSpec xs m Q X) ∧
     (∀ {xs m Q X}, v2TcDestroySpec xs m Q X → lkTcDestroyFullExtSpec xs m Q X) ∧
     (∀ {xs m Q X}, v2LevelIsGeqSpec xs m Q X → lkLevelIsGeqLeSpec xs m Q X) ∧
     (∀ {xs m Q X}, v2ExprInst1Spec xs m Q X → lkExprInstantiate1LeSpec xs m Q X) ∧
     (∀ {xs m Q X}, v2ExprEqvSpec xs m Q X →
       UnivTcCicUnifiedWpExprEq.lkExprEqvHeapSpec xs m Q X)) ∧
    (∀ {rt o : BitVec 64} {H H' : LkHeapMap} {ext : AllocMap} {cv : LkConstructorVal}
      {F : Mem 64 → Prop} {m : Mem 64},
      cv.isUnsafe = false → LkConstructorVal.Realizes H LkPersistMap.empty cv o →
      v2HeapInv H (bagAdd (v2BagOfOptPtr o) (bagSingle o)) →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr o) (bagSingle o)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle o))) H H' →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) (storeMem m i8 (o + 48#64) 1#8) →
      False) ∧
    (Func.wpRoInd v2WitRo v2WitEnv v2WitPsi lk_sf_v2_check_single_file_std3.body
      (v2WitSlabPtr, 4096#64, v2WitFilePtr, BitVec.ofNat 64 v2WitFileBs.length, v2WitHitsPtr, ())
      v2WitMemSf
      (fun (rc64, ()) m' =>
        (∃ hits Rh, (cell64 v2WitHitsPtr hits ⋆ Rh) m') ∧
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure v2WitFileBs = some ds ∧
          SfStreamSoundCastB8))
      (fun _ _ _ _ => False)) := by
  have hG := sfV2RoFramedGateEnv_has_all v2WitRo v2WitPsi
  have h4 := sfCanonΓL1_has_4_roDisj v2WitRo
  exact ⟨⟨hG.1, hG.2.1, hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h4.1, h4.2.2.2⟩,
    ⟨sfSafeEnvInv_empty _ 0x1000#64 (by decide), sfSafeTcInv_mvLocal 0x2000#64 0x3000#64,
     fun _ _ _ h => lkDeclStd3GateOk_to_sfSupportedDecl h⟩,
    ⟨fun h => v2_envContains_of_local h, fun h => v2_envFindRt_of_local h,
     fun h => v2_tcDestroy_of_fullExt h, fun h => v2_levelIsGeq_of_le h,
     fun h => v2_exprInst1_of_le h, fun h => v2_exprEqv_of_heap h⟩,
    fun hS hCv hI hI' hm hle hm' =>
      v2CtorValSetUnsafeSpec_shared_store_false hS hCv hI hI' hm hle hm',
    lk_sf_v2_driver_wp_zero_hyp_witness.2.2.2.2.2.2.1⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_capstone_wire_top_zero_hyp
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2CapstoneWireTop OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 lk_sf_v2_capstone_wire_arenaSpecLiftNoWrap_dom
#assert_std3 lk_sf_v2_capstone_wire_gates_and_ind
#assert_std3 lk_sf_v2_capstone_wire_top_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireTop
