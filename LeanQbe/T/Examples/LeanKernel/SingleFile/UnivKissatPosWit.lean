/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Positive Kissat Mode-V Non-Vacuity Witness (`SingleFile/UnivKissatPosWit`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
positive non-vacuity capstone for the `1,398`-fn Kissat Mode-V verification stack:

1. **Zero-Hypothesis (`isForall = false`, compile-time `#eval` verified!) Master Theorem
   (`kissat_modeV_stream_and_bin_nonvacuous_zero_hyp`):**
   - `sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true` (and `sfUnivModeVArenaDomSafe`,
     `sfUnivModeVArenaDom`),
   - `sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat` (step-indexed 19-rule CastB policy,
     alongside `sfCheckStreamPolicyBool bs_kissat = true` and the sharpness obstruction
     `¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat`),
   - Exact non-empty decoding `∃ ds, sfDecodeFilePure bs_kissat = some ds ∧ ds = bs_kissat_decls ∧
     ds ≠ [] ∧ ds.length = 10`, plus `mv_kissat` (`12` pins, omits `fakeNativeBinRc`),
   - Positive Kissat `bvSolveVerifiedBin` execution (`∃ rc, rc = 0 ∧ NativeBinAlignedSlabIndep
     bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc ∧ Qbe3WpSingleton ...`) derived via
     `bvSolve_universal_alignedSlabIndep` + `NativeBinMulti.bvSolve_nonvacuous_empty` +
     `evalNativeBinRc_eq_of_alignedSlabIndep`, alongside `kissatUnsatExpr.Unsat`,
     `kissatXorSelfExpr.Unsat`, and `¬ kissatSatExpr.Unsat`,
   - Unconditional `5/6` binary slab-independence (`multi5_universal_alignedSlabIndep`) + concrete
     non-vacuity across all `6` binaries (`bvSolve`, `cec`, `cecFd`, `arisca`, `lrat`, `order`),
   - Concrete finite-`Mem 64` positive Mode-V execution on `#[bs_kissat, mv_kissat]`
     (`nv_kissat_modeV_arena_total_safe_concrete_mem` on concrete `nvKissatRoState`), real compiled
     C0 enforcement audit (`SfC0EnforcementAudit nvKissatRoState`), `bs_kissat_cic` (`10` decls),
     and adversarial fail-closed witnesses (`bs_kissat_sorry`, `bs_kissat_bad_hdr`,
     `bs_kissat_sat_forged`).
2. **Arch-Free Mode-V `hbodySpec` on `#[nvEmptyLksfBytes, mvBs]` (`sfModeVEmptySafeDom`,
   `sfModeVEmptySafe_hbodySpec`):**
   - Decidable domain admitting BOTH `#[nvEmptyLksfBytes, mv_kissat]` (all `12` real Kissat pins)
     and `#[nvEmptyLksfBytes, nvValidLkmvBlob]`, discharging `lk_sf_check_arena_native.body` in
     `sfCanonΓ` with `0` extra WP/driver hypotheses so X64/Arm64 `RoCodeImage` tests immediately
     obtain positive `img.Returns ... (lkSfArenaAbiModeV sfSlabLen) #[nvEmptyLksfBytes, mv_kissat]`
     and strict non-vacuity of `sfUnivModeVArenaDomChecked`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatPosWit leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatPosWit

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
open scoped LeanQbe.T.FC

public section

/-! ## 1. Concrete `RoState` & `0`-Hypothesis Master Kissat Non-Vacuity Theorem -/

/-- Concrete arch-free `RoState` binding `"lk_sf_mode_v_cb"` and `"lk_sf_corevm_exec_cb"` to
non-null addresses (`0x400000#64`, `0x401000#64`) for `0`-hypothesis concrete-memory witnesses. -/
@[expose] def nvKissatRoState : RoState where
  addr := fun _ => none
  mem := ∅
  codeAddr := fun s =>
    if s == "lk_sf_mode_v_cb" then some 0x400000#64
    else if s == "lk_sf_corevm_exec_cb" then some 0x401000#64
    else none

/-- **Master Arch-Free `0`-Hypothesis (`isForall = false`!) Kissat Mode-V Non-Vacuity Theorem
(`kissat_modeV_stream_and_bin_nonvacuous_zero_hyp`, `<= std3`):**
Proves with ZERO outer hypotheses that the concrete Kissat Mode-V stream `#[bs_kissat, mv_kissat]`
and the `bvSolveVerifiedBin` / `multi5VerifiedBins` native-binary verification stack are strictly
non-vacuous:
1. Safe Mode-V domain membership (`sfUnivModeVArenaDomChecked`, `sfUnivModeVArenaDomSafe`,
   `sfUnivModeVArenaDom`) on `#[bs_kissat, mv_kissat]`,
2. Step-indexed 19-rule CastB policy (`sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat`,
   `sfCheckStreamPolicyBool bs_kissat = true`, plus sharpness `¬ sfUnivStreamPolicyOk ...`),
3. Exact non-empty pure decoding `∃ ds, sfDecodeFilePure bs_kissat = some ds ∧ ds = bs_kissat_decls
   ∧ ds ≠ [] ∧ ds.length = 10`, plus `mv_kissat` (`12` pins, omits `fakeNativeBinRc`),
4. Positive `bvSolveVerifiedBin` execution (`∃ rc, rc = 0 ∧ NativeBinAlignedSlabIndep ... rc ∧
   Qbe3WpSingleton ...`) wired through `bvSolve_universal_alignedSlabIndep` +
   `NativeBinMulti.bvSolve_nonvacuous_empty` + `evalNativeBinRc_eq_of_alignedSlabIndep`, plus
   `kissatUnsatExpr.Unsat`, `kissatXorSelfExpr.Unsat`, and `¬ kissatSatExpr.Unsat`,
5. Unconditional `5/6` universal slab-independence (`multi5_universal_alignedSlabIndep`) + concrete
   non-vacuity of all `6` verified binaries (`bvSolve`, `cec`, `cecFd`, `arisca`, `lrat`, `order`),
6. Concrete finite-`Mem 64` positive Mode-V execution on `#[bs_kissat, mv_kissat]`
   (`lkSfModeVArenaSpec` with `nvPosModeVDeclStepSpec 0#32`), real compiled-C0 enforcement audit
   (`SfC0EnforcementAudit nvKissatRoState`), `bs_kissat_cic` (`10` decls), and adversarial
   fail-closed witnesses (`bs_kissat_sorry`, `bs_kissat_bad_hdr`, `bs_kissat_sat_forged`). -/
theorem kissat_modeV_stream_and_bin_nonvacuous_zero_hyp :
    -- 1. Safe Mode-V arena domain membership on concrete `#[bs_kissat, mv_kissat]`:
    (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      sfUnivModeVArenaDomSafe #[bs_kissat, mv_kissat] = true ∧
      sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true) ∧
    -- 2. Step-indexed 19-rule CastB stream policy (non-vacuous!) on `bs_kissat`:
    (sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      sfCheckStreamPolicyBool bs_kissat = true ∧
      ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat) ∧
    -- 3. Exact non-empty `LKSF` & `LKMV` decoding (`10` decls, `12` pins, no `fakeNativeBinRc`):
    ((∃ ds, sfDecodeFilePure bs_kissat = some ds ∧ ds = bs_kissat_decls ∧
        ds ≠ [] ∧ ds.length = 10) ∧
      ∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
        blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
        blob.pins.length = 12 ∧
        blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true) ∧
    -- 4. Positive Kissat `bvSolveVerifiedBin` execution (`rc = 0` via universal slab-indep):
    ((∃ rc : UInt64, rc = 0 ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc ∧
        Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          ByteArray.empty ByteArray.empty (zeroByteArray 0)) ∧
      BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
      BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧ kissatXorSelfExpr.Unsat ∧
      BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat) ∧
    -- 5. Unconditional `5/6` universal `NativeBinAlignedSlabIndep` + `6/6` concrete non-vacuity:
    ((∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) ∧
      NativeBinAlignedSlabIndep cecVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
      NativeBinAlignedSlabIndep cecFdVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
      NativeBinAlignedSlabIndep ariscaVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
      NativeBinAlignedSlabIndep lratVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
      NativeBinAlignedSlabIndep orderVerifiedBin (ByteArray.mk #[0]) ByteArray.empty 0 0) ∧
    -- 6. Concrete finite-`Mem 64` Mode-V execution on `#[bs_kissat, mv_kissat]`, C0 audit,
    --    `bs_kissat_cic`, & adversarial negative witnesses:
    (let mvAddr : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat.length
     let inBufs : List (BitVec 64 × List UInt8) := [(0x140008#64, bs_kissat), (mvAddr, mv_kissat)]
     let scrBufs : List (BitVec 64 × List UInt8) :=
       [(0x100000#64, List.replicate sfSlabLen 0), (0x140000#64, List.replicate 8 0)]
     let m0 := nvModeVArenaMem bs_kissat mv_kissat
     (arenaMem inBufs ⋆ arenaMem scrBufs) m0 ∧
     lkSfModeVArenaSpec nvKissatRoState lkTcStateDestroyExtSpec (nvPosModeVDeclStepSpec 0#32)
       (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
       (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
         (cell64 0x140000#64 hits ⋆ Rh) m')
       (fun _ _ _ _ => False)) ∧
    SfC0EnforcementAudit nvKissatRoState ∧
    (sfDecodeFilePure bs_kissat_cic = some bs_kissat_cic_decls ∧
      bs_kissat_cic_decls.length = 10 ∧
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat_cic ∧
      sfCheckStreamPolicyBool bs_kissat_sorry = false ∧
      sfDecodeFilePure bs_kissat_bad_hdr = none ∧
      sfDecodeFilePure bs_kissat_sat_forged = some bs_kissat_sat_forged_decls) := by
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  -- Positive `bvSolveVerifiedBin` `rc = 0` derived through `bvSolve_universal_alignedSlabIndep`:
  obtain ⟨hsiEmpty, hwpEmpty⟩ := bvSolve_nonvacuous_empty
  obtain ⟨rcU, hsiU⟩ :=
    bvSolve_universal_alignedSlabIndep ByteArray.empty ByteArray.empty 0 hwpEmpty
  have hrcEq : rcU = 0 :=
    (evalNativeBinRc_eq_of_alignedSlabIndep hsiU hwpEmpty).symm.trans
      (evalNativeBinRc_eq_of_alignedSlabIndep hsiEmpty hwpEmpty)
  -- Concrete finite-`Mem 64` Mode-V execution on `#[bs_kissat, mv_kissat]`:
  have hMvConc := nv_kissat_modeV_arena_total_safe_concrete_mem nvKissatRoState
    (pCb := 0x400000#64) (pExec := 0x401000#64) rfl rfl
  exact
    ⟨⟨sfUnivModeVArenaDomChecked_bs_mv_kissat,
      sfUnivModeVArenaDomSafe_bs_mv_kissat,
      sfUnivModeVArenaDom_bs_mv_kissat⟩,
     ⟨sfUnivStepStreamPolicyOk_bs_kissat,
      sfCheckStreamPolicyBool_bs_kissat,
      not_sfUnivStreamPolicyOk_bs_kissat⟩,
     ⟨⟨bs_kissat_decls, sfDecodeFilePure_bs_kissat.1, rfl,
       sfDecodeFilePure_bs_kissat.2.1, sfDecodeFilePure_bs_kissat.2.2⟩,
      ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩,
     ⟨⟨rcU, hrcEq, hsiU, hwpEmpty⟩,
      kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
      kissatXorSelfProgBytes_parse, kissatXorSelfExpr_unsat,
      kissatSatProgBytes_parse, kissatSatExpr_not_unsat⟩,
     ⟨multi5_universal_alignedSlabIndep,
      cec_nonvacuous_empty.1,
      cecFd_nonvacuous_empty.1,
      arisca_nonvacuous_empty.1,
      lrat_nonvacuous_empty.1,
      order_nonvacuous_unaligned1.1⟩,
     ⟨hMvConc.2.2.2.1, hMvConc.2.2.2.2⟩,
     sfC0EnforcementAudit_proved nvKissatRoState,
     ⟨sfDecodeFilePure_bs_kissat_cic, rfl,
      sfUnivStepStreamPolicyOk_bs_kissat_cic,
      sfCheckStreamPolicyBool_bs_kissat_sorry,
      sfDecodeFilePure_bs_kissat_bad_hdr,
      sfDecodeFilePure_bs_kissat_sat_forged.1⟩⟩

/-! ## 2. Arch-Free Mode-V `hbodySpec` on `#[nvEmptyLksfBytes, mvBs]` (`mv_kissat` & Valid Blobs) -/

/-- Decidable Mode-V domain restricting `ins[0]! = nvEmptyLksfBytes` (`20` B valid empty `LKSF`
stream) paired with ANY Mode-V blob `ins[1]!` admitted by `sfUnivModeVArenaDomSafe` (including
BOTH real 12-pin `mv_kissat` AND 1-pin `nvValidLkmvBlob`!). -/
@[expose] def sfModeVEmptySafeDom : NativeDom :=
  fun ins => decide (ins.size = 2 ∧ ins[0]! = nvEmptyLksfBytes) && sfUnivModeVArenaDomSafe ins

theorem sfModeVEmptySafeDom_mv_kissat :
    sfModeVEmptySafeDom #[nvEmptyLksfBytes, mv_kissat] = true := by
  have hFits : nvEmptyLksfBytes.length + mv_kissat.length + sfSlabLen + 8 ≤
      maxNativeArenaBytes := by
    have hK := bs_kissat_mv_kissat_arena_fits
    have h20 : 20 ≤ bs_kissat.length := by
      have h := sfDecodeFilePure_bs_kissat.1
      unfold sfDecodeFilePure at h
      by_cases hlt : bs_kissat.length < sfHdrSize
      · rw [ite_eq_left hlt] at h; cases h
      · unfold sfHdrSize at hlt; omega
    have hE : nvEmptyLksfBytes.length = 20 := by decide
    omega
  have hSafe : sfUnivModeVArenaDomSafe #[nvEmptyLksfBytes, mv_kissat] = true :=
    sfUnivModeVArenaDomSafe_of_lens_and_safe hFits sfModeVBlobHeaderSafe_mv_kissat
  unfold sfModeVEmptySafeDom
  simp only [Bool.and_eq_true, decide_eq_true_eq, hSafe, and_true]
  exact ⟨rfl, rfl⟩

theorem sfModeVEmptySafeDom_valid :
    sfModeVEmptySafeDom #[nvEmptyLksfBytes, nvValidLkmvBlob] = true := by
  unfold sfModeVEmptySafeDom
  rw [sfUnivModeVArenaDomSafe_empty_valid]
  decide

theorem sfModeVEmptySafeDom_implies_domChecked {ins : NativeInputs}
    (h : sfModeVEmptySafeDom ins = true) :
    sfUnivModeVArenaDomChecked ins = true := by
  unfold sfModeVEmptySafeDom at h
  simp only [Bool.and_eq_true] at h
  exact sfUnivModeVArenaDomChecked_eq_safe.symm ▸ h.2

theorem sfModeVEmptySafeDom_implies_modeVArenaDom {ins : NativeInputs}
    (h : sfModeVEmptySafeDom ins = true) :
    sfUnivModeVArenaDom ins = true := by
  unfold sfModeVEmptySafeDom at h
  simp only [Bool.and_eq_true] at h
  exact sfUnivModeVArenaDomSafe_implies_modeVArenaDom h.2

theorem sfModeVEmptySafeDom_implies_arenaDom (ins : NativeInputs)
    (h : sfModeVEmptySafeDom ins = true) :
    nativeArenaDom (lkSfArenaAbiModeV sfSlabLen) maxNativeArenaBytes ins = true :=
  sfUnivModeVArenaDom_implies_arenaDom ins (sfModeVEmptySafeDom_implies_modeVArenaDom h)

/-- **Zero-Extra-Hypothesis Mode-V `hbodySpec` for `sfModeVEmptySafeDom`** (admitting
`#[nvEmptyLksfBytes, mv_kissat]` with ALL `12` real Kissat pins and `#[nvEmptyLksfBytes,
nvValidLkmvBlob]`): discharges the exact `hbodySpec` obligation of `lkSfX64_spec_of_entries_modeV`
with `0` loop/TC/driver assumptions because `sfDecodeFilePure nvEmptyLksfBytes = some []` while
still executing real `lk_sf_decode_file`, `lk_sf_decode_mode_v_blob`, `lk_sf_check_file_mode_v`,
`lk_tc_state_init`, `lk_cpp0_accel_hooks_init`, `lk_sf_check_file_from_empty`,
`lk_tc_state_destroy`, `lk_sf_free_mode_v_spec`, and `lk_rt_destroy`! -/
theorem sfModeVEmptySafe_hbodySpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : ∀ ro, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) (modeV : Bool) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    ∀ ro, RoConformsAt lkSfAdLayerMod ro →
      (∃ pCb : BitVec 64, ro.codeAddr "lk_sf_mode_v_cb" = some pCb) →
      (∃ pExec : BitVec 64, ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) →
      ∀ ins, sfModeVEmptySafeDom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m0, (arenaMem inBufs ⋆ arenaMem scrBufs) m0 → ro.mem.inter m0 = ∅ →
          Func.wpRoInd ro (Γ ro) (sfAdCodeSpec Γplain Γ ro) lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
              sfDriverNativePostCastB LkAxiomIsCanonStd3 ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False) := by
  intro Γplain Γ ro _ ⟨pCb, hCb⟩ ⟨pExec, hEx⟩ ins hdom inBufs scrBufs hin hscr hnwi _ m0 hm _
  unfold sfModeVEmptySafeDom at hdom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨hsz, hEmpty0⟩, hSafe⟩ := hdom
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
    have hli2 : inBufs.length = 2 := hli.trans hsz
    rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
    rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
    have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
    have hmb : mb = ins[1]! := by rw [getElem!_pos ins 1 (by omega)]; exact hgi 1 (by omega)
    have hsb : sb = List.replicate sfSlabLen 0 := by
      simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
        hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
    have hhb : hb = List.replicate 8 0 := by
      simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
        hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
    have hfp0' : filePtr = 0#64 := by simpa using hfp0
    subst hfb; subst hmb; subst hsb; subst hhb; subst hfp0'
    have hArgs : nativeArgs [(0#64, ins[0]!), (mvPtr, ins[1]!)]
        [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)]
        (lkSfArenaAbiModeV sfSlabLen).args.toList =
        (slabPtr, BitVec.ofNat 64 sfSlabLen, 0#64, BitVec.ofNat 64 ins[0]!.length,
          mvPtr, hitsPtr, ()) := by
      simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]
      rfl
    rw [hArgs]
    have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
      change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
        Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
      rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
    have hmNull : (region slabPtr (BitVec.ofNat 64 sfSlabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
          if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide]
      dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
      rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
      rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
      have hReg : ((bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]!) ⋆
          (region slabPtr sfSlabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
        sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
          ⟨List.replicate sfSlabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        fperm (sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
            region slabPtr sfSlabLen ⋆ emp)) m0))
    have hWp := lk_sf_check_arena_native_nullFile_wp deps modeV ro (hL1Le ro) hndRt
      (inLen := BitVec.ofNat 64 ins[0]!.length) (mvPtr := mvPtr) hmNull
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, Rh, hm'⟩
    have hmHits : ∃ Rh', (cell64 hitsPtr 0#64 ⋆ Rh') m' := by
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨_, by fperm hm'⟩
      · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨_, by fperm hm'⟩
    obtain ⟨Rh', hmH⟩ := hmHits
    have hmH' : (Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr) ⋆ Rh') m' := hmH
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 (0#64 : BitVec 64).toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (by rw [Int.toBytes_length]; decide) hmH'
      rwa [Int.toBytes_length] at h0
    refine ⟨#[Int.toBytes 8 (0#64 : BitVec 64).toInt],
      ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (by simpa using hld), ?_⟩
    unfold sfDriverNativePostCastB
    rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  · have hMvSafe := sfUnivModeVArenaDomSafe_mv_safe hSafe
    have hPre : lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec (fun _ _ _ _ => False)
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m')
        (fun _ _ _ _ => False) :=
      lkSfModeVArenaSpec_univ_total_safe_domSafe (DeclPre := fun _ => False)
        (EnvInv := nvWfEnvInv) (TcInv := nvWfTcInv) (MvTcInv := nvWfTcInv)
        (fun _ _ _ _ _ _ h _ => False.elim h) hSafe hin hscr hnwi hm hfp0
        (fun _ => hCb) (fun _ => hEx)
        (fun ds hdec d hd => by
          rw [hEmpty0, nvEmptyLksfBytes_decode] at hdec
          cases Option.some.inj hdec; cases hd)
        (fun st envRaw _ => nvWfEnvInv_empty st envRaw)
        (fun st stRaw envRaw nm _ _ hNm => nvWfTcInv_init st stRaw envRaw nm _ hNm)
        (fun _ st blk nm _ hNm => nvWfTcInv_init st blk 0#64 nm 0#64 hNm)
        (fun _ blk _ => nvWfTcInv_mvLocal _ blk)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF => False.elim hF)
        (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF
            exact False.elim hF)
    have hMvSnd := sfModeVBlobHeaderSafe_sound hMvSafe.2
    exact lk_sf_check_arena_native_modeV_hbody_castB_bridge deps api hL2Sub modeV ro (hL1Le ro)
      hndRt hfl hsc (by decide) lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro (hL1Le ro)) hndRt
        hfl hsc (Nat.le_refl _))
      (S_declIn := fun _ _ _ _ => False) (S_declOut := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
      hsz hin hscr hnwi (fun _ => hMvSnd.1) (fun _ => hMvSnd.2) hm
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
      (fun _ => hPre) (fun _ => hPre)

end

/-! ## 3. Compile-Time `0`-Hypothesis (`isForall = false`) & `100%` Direct `#assert_std3` Guards -/

-- Compile-time `isForall = false` (strictly 0-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``kissat_modeV_stream_and_bin_nonvacuous_zero_hyp
  let some info := env.find? nm
    | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 nvKissatRoState
#assert_std3 kissat_modeV_stream_and_bin_nonvacuous_zero_hyp
#assert_std3 sfModeVEmptySafeDom
#assert_std3 sfModeVEmptySafeDom_mv_kissat
#assert_std3 sfModeVEmptySafeDom_valid
#assert_std3 sfModeVEmptySafeDom_implies_domChecked
#assert_std3 sfModeVEmptySafeDom_implies_modeVArenaDom
#assert_std3 sfModeVEmptySafeDom_implies_arenaDom
#assert_std3 sfModeVEmptySafe_hbodySpec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatPosWit
