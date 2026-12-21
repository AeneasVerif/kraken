/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsIndOut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl Kissat Mode-V Steps: `0`-Hyp Witness & `#77` `withNb` Bridge
(`SingleFile/UnivKissat10ModeVStepsWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) compact witness shard
closing the 10-declaration Kissat Mode-V prefix chain:

1. **`kissat10_modeV_steps_zero_hyp_witness`** (`0` hypotheses, `isForall = false` verified at
   compile time via `#eval`!): simultaneously exercises:
   - Exact stream lengths (`bs_kissat_decls.length = 10`, `(kissat10MkDecls 0 20).length = 10`,
     `(kissat10MkDecls 20 20).length = 10`) and verbatim `rfl` alignment on all 5 prelude
     inductives (`False`, `Nat`, `String`, `ByteArray`, `Eq`).
   - All 9 pure type-theory `DeclAddOutcomeCastB7` steps (`k = 0..8 → 9`) constructing
     `envKissat9ModeV` (`ret = 0`) with full `kissat10ExactPrefixInv 0 9` meta-theory.
   - Both honest sharpness obstructions: raw `.lit (.strVal _)` refuting `TrEnvCastB` without
     `Char` on a concrete `LkEnv`, and pure CIC `¬ IsDefEqCastB ... (trNatLit 0) (trNatLit 20)`
     on `envKissat9ModeV`.
   - Live `MR 67` native Kissat acceleration (`bvSolveVerifiedBin` → `evalNativeBinRc = 20` on
     `kissatUnsatBA` + `kissatFuelBA`, `NativeBinAlignedSlabIndep ... 20`, `64 KiB` agreement,
     `BVProg.parse`, `kissatUnsatExpr.Unsat`).
   - All 10 Mode-V `DeclAddOutcomeCastB7` steps (`k = 0..9 → 10`) on `kissat10MkDecls 20 20`,
     folding `#77` `kissat10ModeVPrefixInv_zero` (`k = 0`) through `kissat10ModeVPrefixInv_step`
     to `kissat10ModeVPrefixInv 10` + `kissat10ExactPrefixInv 20 10` with terminal closure
     (`¬ False` + `HasTypeCast` + `HasTypeCastB` typing of `vNameKissatUnsatOk`).
2. **`kissat10_modeV_prefixGuided_withNb_bridge`**: direct `#77` Pass-2 `withNb`
   (`sfCanonΓWithNb`) instantiation of
   `lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_withNb_total_domChecked` at
   `PrefixInv := kissat10ModeVPrefixInv` and `hExtra0 := kissat10ModeVPrefixInv_zero`, proving
   compile-time signature compatibility with `#77 LoopCastB7` & `MR 96`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsWitness

open scoped LeanQbe.T.FC LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon hiding sfCanonΓ_of_L1
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsIndOut

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsWitness leaked arch imports: {arch.toList}"

private def rawStrWpCtorVal : LkConstructorVal :=
  { toConstantVal :=
      { name := lkStrName2 "NativeBinWp" "mk_bv_unsat"
      , levelParams := []
      , type :=
          .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
            (.lit (.strVal kissatUnsatProgBytes)))
            (.lit (.natVal kissatUnsatProgNat)))
            (.lit (.natVal kissatFuelNat)))
            (.lit (.natVal kissatWorkCap)) }
  , induct := lkStrName1 "NativeBinWp"
  , cidx := 0
  , numParams := 0
  , numFields := 0
  , isUnsafe := false }

private def rawStrLkEnv : LkEnv :=
  { constants := [(lkStrName2 "NativeBinWp" "mk_bv_unsat", .ctorInfo rawStrWpCtorVal)] }

private theorem rawStrLkEnv_find :
    rawStrLkEnv.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") =
      some (.ctorInfo rawStrWpCtorVal) := by
  simp [rawStrLkEnv, LkEnv.find?]

public section

/-! ## 1. Genuine `0`-Hypothesis (`isForall = false`) Master 10-Step Witness -/

/-- **Wave-E6 Concrete `0`-Hypothesis (`isForall = false`) 10-Decl Kissat Mode-V Master Witness:**
simultaneously witnesses:
1. `bs_kissat_decls` / `kissat10MkDecls` lengths (`= 10`) and `rfl`-agreement on inductives
   `0, 1, 2, 4, 5`;
2. ALL 9 pure-CIC `DeclAddOutcomeCastB7` steps (`k = 0..8 → 9`) constructing `envKissat9ModeV`
   (`ret = 0`) + full `kissat10ExactPrefixInv 0 9`;
3. Both honest sharpness obstructions (concrete raw `.lit (.strVal _)` `¬ TrEnvCastB` without
   `Char`, and pure CIC `¬ IsDefEqCastB ... (trNatLit 0) (trNatLit 20)` on `envKissat9ModeV`);
4. Live `MR 67` native Kissat acceleration (`evalNativeBinRc bvSolveVerifiedBin ... = 20`,
   `NativeBinAlignedSlabIndep ... 20`, `64 KiB` agreement, `BVProg.parse`, `Unsat`);
5. ALL 10 Mode-V `DeclAddOutcomeCastB7` steps (`k = 0..9 → 10`) on `kissat10MkDecls 20 20` +
   `kissat10ModeVPrefixInv 0` (`hExtra0`) + `kissat10ModeVPrefixInv 10` +
   `kissat10ExactPrefixInv 20 10` + terminal `¬ False` + `HasTypeCast` + `HasTypeCastB` typing
   of `vNameKissatUnsatOk` (`vThmTy ... 20`)! -/
theorem kissat10_modeV_steps_zero_hyp_witness :
    -- (1) Stream lengths & verbatim inductive alignment with `bs_kissat_decls`
    (bs_kissat_decls.length = 10 ∧
      (kissat10MkDecls 0 20).length = 10 ∧
      (kissat10MkDecls 20 20).length = 10 ∧
      bs_kissat_decls[0]? = (kissat10MkDecls 0 20)[0]? ∧
      bs_kissat_decls[1]? = (kissat10MkDecls 0 20)[1]? ∧
      bs_kissat_decls[2]? = (kissat10MkDecls 0 20)[2]? ∧
      bs_kissat_decls[4]? = (kissat10MkDecls 0 20)[4]? ∧
      bs_kissat_decls[5]? = (kissat10MkDecls 0 20)[5]?) ∧
    -- (2) Pure type theory `k = 0..8 → 9` on `envKissat9ModeV` (`ret = 0`)
    ((∀ (k : Nat) (hk : k < 9),
        DeclAddOutcomeCastB7 (kissatPrefixBud 0 k) (kissatPrefixBud 0 k)
          (kissatPrefixLkEnv 0 k) (kissatPrefixEnv 0 k) (kissatPrefixOc k)
          ((kissat10MkDecls 0 0)[k]'(by simp [kissat10MkDecls]; omega))
          (kissatPrefixBud 0 (k + 1)) (kissatPrefixBud 0 (k + 1))
          (kissatPrefixLkEnv 0 (k + 1)) (kissatPrefixEnv 0 (k + 1)) (kissatPrefixOc (k + 1))) ∧
      kissat10ExactPrefixInv 0 9 budKissat9ModeV budKissat9ModeV ocKissat10
        (lkenvKissat9Mk 0) envKissat9ModeV) ∧
    -- (3) Honest sharpness obstructions (`raw strVal` without `Char`; pure CIC `0 ≠ 20`)
    ((∃ lkenvRaw : LkEnv,
        ¬ TrEnvCastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat10 lkenvRaw) ∧
      ¬ IsDefEqCastB InBound8 budKissat9ModeV envKissat9ModeV (fun _ _ _ _ _ _ => False) 0
        (fun _ => 1) [] (trNatLit 0) (trNatLit 20) (.const vNameNat [])) ∧
    -- (4) Live `MR 67` native Kissat acceleration (`bvSolveVerifiedBin` → UNSAT `20`)
    (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA 8192 20 ∧
      (∃ rc64 : UInt64,
        NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA kissatWorkCap
          rc64 ∧
        evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA kissatWorkCap bvSolve_kissatUnsat_qbe3WpSingleton = rc64) ∧
      BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
      kissatUnsatExpr.Unsat) ∧
    -- (5) Full `10/10` Mode-V chain (`k = 0..9 → 10`) + `PrefixInv 0` + `PrefixInv 10` closure
    (kissat10ModeVPrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
        {} Spec.VEnv.empty ∧
      (∀ (k : Nat) (hk : k < 10),
        DeclAddOutcomeCastB7 (kissatPrefixBud 20 k) (kissatPrefixBud 20 k)
          (kissatPrefixLkEnv 20 k) (kissatPrefixEnv 20 k) (kissatPrefixOc k)
          ((kissat10MkDecls 20 20)[k]'(by simp [kissat10MkDecls]; omega))
          (kissatPrefixBud 20 (k + 1)) (kissatPrefixBud 20 (k + 1))
          (kissatPrefixLkEnv 20 (k + 1)) (kissatPrefixEnv 20 (k + 1))
          (kissatPrefixOc (k + 1))) ∧
      kissat10ModeVPrefixInv 10 budKissat10 budKissat10 ocKissat10 lkenvKissat10Mk envKissat10 ∧
      kissat10ExactPrefixInv 20 10 budKissat10 budKissat10 ocKissat10 lkenvKissat10Mk
        envKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      HasTypeCast envKissat10 ocKissat10 0 [] (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
      HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)) := by
  obtain ⟨h0, h1, h2, h4, h5⟩ := bs_kissat_decls_eq_mk_inducts
  obtain ⟨_, _, hSi20, hRc20, hParse, hUnsat⟩ := bvSolve_kissatUnsat_modeV_accel_bundle
  obtain ⟨hP10, hNoF, hCast, hCastB⟩ := kissat10_prefixInv_chain_0_to_10
  have hObsRaw : ¬ TrEnvCastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat10 rawStrLkEnv :=
    obstruct_raw_bs_kissat_strVal_noChar rawStrLkEnv_find rfl
  exact ⟨⟨bs_kissat_decls_length, kissat10MkDecls_length 0 20, kissat10MkDecls_length 20 20,
      h0, h1, h2, h4, h5⟩,
    ⟨fun k hk => kissat10_all10_declAddOutcomeCastB7 0 k (by omega),
      kissat10ExactPrefixInv_holds 0 9 (by decide)⟩,
    ⟨⟨rawStrLkEnv, hObsRaw⟩, obstruct_pure_cic_envKissat9ModeV_0_ne_20⟩,
    ⟨hRc20, hSi20, bvSolve_kissatUnsat_64K_alignedSlabIndep, hParse, hUnsat⟩,
    ⟨kissat10ModeVPrefixInv_zero, fun k hk => kissat10_all10_declAddOutcomeCastB7 20 k hk,
      hP10, kissat10ExactPrefixInv_holds 20 10 (by decide), hNoF, hCast, hCastB⟩⟩

/-! ## 2. Direct `#77 LoopCastB7` Pass-2 `withNb` Prefix-Guided Bridge Instantiation -/

/-- **Direct `#77 LoopCastB7` (`sfCanonΓWithNb`) Prefix-Guided Mode-V Bridge for
`kissat10ModeVPrefixInv`:** instantiates
`lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_withNb_total_domChecked` directly with
`PrefixInv := kissat10ModeVPrefixInv` and `hExtra0 := kissat10ModeVPrefixInv_zero`, verifying
exact compile-time signature compatibility with `#77` & `MR 96`! -/
theorem kissat10_modeV_prefixGuided_withNb_bridge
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
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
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
      SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hStep : ∀ (ds : List LkDecl), sfDecodeFilePure ins[0]! = some ds →
      ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
        SfLoopStepSoundPrefixGuided CanonAxOk ds kissat10ModeVPrefixInv sfTcStateInitMem
          (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
          S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks) :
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
            ∃ ds, sfDecodeFilePure ins[0]! = some ds ∧
              SfStreamSoundCastB7Ext (kissat10ModeVPrefixInv ds.length)))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_withNb_total_domChecked deps api hL2Sub
    ro bins hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hEnvInit hTcInit
    hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut
    kissat10ModeVPrefixInv_zero hStep

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``kissat10_modeV_steps_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall || !info.type.isAppOf ``And then
    throwError "{nm} must be 0-hypothesis conjunction (`isForall = false`), got: {info.type}"

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 kissat10_modeV_steps_zero_hyp_witness
#assert_std3 kissat10_modeV_prefixGuided_withNb_bridge

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsWitness
