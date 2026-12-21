/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Mode-V Non-Inductive Wiring Master Witness
(`SingleFile/UnivModeVNonIndWireWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
compile-time `isForall = false` check, `0` `sorry`) standalone `0`-hypothesis master witness
certifying every constructive discharge and every formal obstruction of `UnivModeVNonIndWireBase`
and `UnivModeVNonIndWireTop`:

1. **Concrete Real-C0 `Γext`, `sfCbOnlyRo` Conformance, & Compiled `lk_env_add_decl` Execution:**
   - `AddDeclCoreExtCompat sfModeVWireExtEnv` + `3/3` realization on `lkSfRtLiveMod`,
   - `"lk_sf_corevm_exec_cb" ∈ lkSfRtLiveMod.fns.map Fn.name`,
   - `CodeSpec.Conforms (sfCbOnlyRo RoState.empty)` on `lkAddDeclIndFullEnv sfModeVWireExtEnv`,
   - Live compiled `Func.wpRoInd` execution of `lk_env_add_decl.body` on concrete `24`-byte
     `quotInit = 1#32` `Mem 64` returning `rc = 0#32` via `sfModeVWire_entry_to_body_fullRo`!
2. **Complete `0`-Hypothesis `SfKissat10PrefixSemPackClean` (`MR 105`) & `3/3` Add-Decl Leaves:**
   - `sfKissat10PrefixSemPackClean_uncond` covering all `11` prefixes `k = 0..10`, `CrMetaBaseWfB`
     for arbitrary positive `v0`, all `4/4` non-inductive steps (`UInt64`, `evalNativeBinRc`,
     `bvSolveRc`, `kissat_unsat_ok`), and `bvSolve_kissatUnsat_evalNativeBinRc_20 = 20#64`,
   - `wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp` (`MR 76 + 98 + 106`),
   - `KeepMetaOnFrame` on `SfDeclStepExtFrame sfTcStateInitMem sfScratchPad` / `[(216#64, st)]`,
   - `lkDeclPinOn = false` across ALL `10/10` decls of both `bs_kissat_decls` and
     `kissat10MkDecls 20 20`.
3. **Complete Formal Obstruction Suite on `MR 103` & `LkSfBucket2HookStepLeaf`:**
   - `obstruct_sfKissat10PrefixSemPack_kissat10ModeV`,
   - `obstruct_sfKissat10PrefixSemPack_kissat10Exact 20`,
   - `obstruct_sfKissat10PrefixSemPack_meta7_ge3 20 3`,
   - `obstruct_bucket2_hBodyImp` instantiated with `0` hypotheses!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native Std.Alloc.Spec Std.Alloc.Spec.Slab Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Core.Spec Env Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.Quot Env.QuotProofs
open LeanKernel.Spec Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open TypeChecker.EngineWpState (SpecMono)
open Decode Kernel Wp Wp2 FullWpPlain FullWpL2Api FullWpL1Dec
open FullWpCanon hiding sfCanonΓ_of_L1
open KissatWitness NativeBinCb NativeBinWp NativeBinMulti UnivNativeBinSlabIndepBitblast
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivMetaIndPreserveBase (InBound8 WFStd3CastB7)
open UnivMetaIndPreserveStepCore (SfMetaIndState7)
open UnivKissatGEnvEnv UnivKissat10HookStepBase UnivKissat10HookStepModeV
open UnivKissat10ModeVStepsBase UnivKissat10ModeVStepsChain
open UnivKissat10Bucket1Plug
open UnivModeVNonIndWireBase UnivModeVNonIndWireTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVNonIndWireWitness leaked arch imports: {arch.toList}"

private theorem envFoldN_append_w (Γ₀ : Env) (ss1 ss2 : List InductiveNestedWp2.EnvStep) :
    InductiveNestedWp2.envFold Γ₀ (ss1 ++ ss2) =
      InductiveNestedWp2.envFold (InductiveNestedWp2.envFold Γ₀ ss1) ss2 := by
  induction ss1 generalizing Γ₀ with
  | nil => rfl
  | cons a t ih => exact ih _

private theorem envFold_extract_quot_w {Γb : Env} {Ψ : CodeSpecEnv}
    {rt pool env : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkEnvAddQuotSpec
      (InductiveNestedWp2.cSpec Γb "lk_expr_eqv" [i64, i64, i64, i64] [i32])
      (InductiveNestedWp2.cSpec Γb "lk_env_add_const" [i64, i64, i64, i64] [i32])
      (InductiveNestedWp2.cSpec Γb "lk_env_find_rt" [i64, i64, i64, i64] [i64])
      (rt, pool, env, ()) m Q (fun _ _ _ _ => False)) :
    InductiveNestedWp2.cSpec
      (InductiveNestedWp2.envFold Γb ((lkQuotAddDeclCoreSteps Γb Ψ).take 22))
      "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, env, ()) m Q (fun _ _ _ _ => False) := by
  let ss := lkQuotAddDeclCoreSteps Γb Ψ
  have hNot : "lk_env_add_quot" ∉ ((ss.take 22).drop 8).map (·.fn.name) := by
    dsimp only [ss, lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide
  have hsp : ss.take 22 = ss.take 7 ++
      ⟨lk_env_add_quot, fun _ => lkEnvAddQuotSpec
        (InductiveNestedWp2.cSpec Γb "lk_expr_eqv" [i64, i64, i64, i64] [i32])
        (InductiveNestedWp2.cSpec Γb "lk_env_add_const" [i64, i64, i64, i64] [i32])
        (InductiveNestedWp2.cSpec Γb "lk_env_find_rt" [i64, i64, i64, i64] [i64])⟩ ::
      (ss.take 22).drop 8 := by
    dsimp only [ss, lkQuotAddDeclCoreSteps, List.take, List.drop, List.append]; rfl
  dsimp only [InductiveNestedWp2.cSpec, InductiveNestedWp2.cCall]
  refine ⟨Q, ?_, fun _ _ hx => hx⟩
  change InductiveNestedWp2.envFold Γb (ss.take 22) "lk_env_add_quot" [i64, i64, i64] [i32]
    (rt, pool, env, ()) m Q (fun _ _ _ _ => False)
  rw [hsp, envFoldN_append_w]
  dsimp only [InductiveNestedWp2.envFold]
  rw [InductiveNestedWp2.envFold_notin _ _ _ _ _ hNot]
  dsimp only [InductiveNestedWp2.envBind]
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem wit_quotInit1_body_exec :
    ∃ m : Mem 64,
      lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => sfBotCodeSpec) RoState.empty
        (0x1000#64, 0#64, 0x2000#64, 9#64, 1#32, 0x3000#64, ()) m
        (fun (rc, ()) m' => rc = 0#32 ∧ m' = m) (fun _ _ _ _ => False) := by
  let b1 : List UInt8 := Int.toBytes 4 ((toBits i32 (1#32 : BitVec 32)).setWidth 32).toInt
  let bMid : List UInt8 := List.replicate 12 0
  let b2 : List UInt8 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let m : Mem 64 := ((b1 ++ bMid) ++ b2).At (0x2000#64 + 32#64)
  have hl1 : b1.length = 4 := Int.toBytes_length 4 _
  have hlM : bMid.length = 12 := List.length_replicate
  have hl2 : b2.length = 8 := Int.toBytes_length 8 _
  have hAt : Eq (((b1 ++ bMid) ++ b2).At (0x2000#64 + 32#64)) m := rfl
  rw [eq_append_At (0x2000#64 + 32#64) (b1 ++ bMid) b2 (by simp [hl1, hlM, hl2]),
    eq_append_At (0x2000#64 + 32#64) b1 bMid (by simp [hl1, hlM])] at hAt
  have h16 : (0x2000#64 + 32#64) + BitVec.ofNat 64 (b1 ++ bMid).length = 0x2000#64 + 48#64 := by
    simp only [List.length_append, hl1, hlM]; decide
  rw [h16] at hAt
  have hSep : (cell (t := i32) (0x2000#64 + 32#64) 1#32 ⋆ cell64 (0x2000#64 + 48#64) 0#64 ⋆
      Eq (bMid.At ((0x2000#64 + 32#64) + BitVec.ofNat 64 b1.length))) m := by
    change ((cell (t := i32) (0x2000#64 + 32#64) 1#32 ⋆
      Eq (bMid.At ((0x2000#64 + 32#64) + BitVec.ofNat 64 b1.length))) ⋆
      cell64 (0x2000#64 + 48#64) 0#64) m at hAt
    fperm hAt
  have hEntry : lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => sfBotCodeSpec) RoState.empty
      (0x1000#64, 0#64, 0x2000#64, 9#64, 1#32, 0x3000#64, ()) m
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = m) (fun _ _ _ _ => False) := by
    dsimp only [lkAddDeclFullEntrySpec]
    refine lkAddDeclIndFullEnv_enter_add_decl ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (by decide : ¬(0x1000#64 = 0#64 ∨ 0x2000#64 = 0#64 ∨ 9#64 = 0#64))]
    dsimp only [Env.QuotProofs.lkCps, lkObjTagSpec]
    rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true)]
    rw [ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32)]
    rw [ite_eq_right (by decide : ¬(9#64 ≠ 9#64))]
    refine envFold_extract_quot_w ?_
    dsimp only [Env.QuotProofs.lkEnvAddQuotSpec, Env.QuotProofs.lkLeanEnvAddQuotSpec,
      Env.QuotProofs.lkCps]
    rw [ite_eq_right (by decide : ¬(0x1000#64 = 0#64 ∨ 0x2000#64 = 0#64))]
    refine ⟨1#32, 0#64, _, hSep, ?_⟩
    rw [ite_eq_left (by decide : (1#32 &&& 1#32) ≠ 0#32)]
    dsimp only
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    dsimp only [lkExpectOkRcSpec]
    rw [ite_eq_right (by decide : ¬((if true then 0#32 else 0#32) ≠ 0#32))]
    exact ⟨rfl, rfl⟩
  have hBotM : CodeSpecMono sfBotCodeSpec := fun _ _ _ _ _ _ _ h _ => False.elim h
  exact ⟨m, sfModeVWire_entry_to_body_fullRo sfBotCodeSpec hBotM RoState.empty _ _ _ hEntry⟩

public section

/-- **Genuine `0`-Hypothesis (`isForall = false`) Master Witness for SingleFile Mode-V
Non-Inductive Wiring (`nv_modeV_nonInd_wire_master_zero_hyp`):**
jointly certifies:
1. Real-C0 `AddDeclCoreExtCompat sfModeVWireExtEnv` + `3/3` realization on `lkSfRtLiveMod` +
   `"lk_sf_corevm_exec_cb" ∈ lkSfRtLiveMod.fns.map Fn.name` + `sfCbOnlyRo_conforms` +
   compiled `lk_env_add_decl.body` execution returning `rc = 0#32` on concrete `24`-byte `Mem 64`;
2. Complete `0`-hypothesis `SfKissat10PrefixSemPackClean (kissat10ExactPrefixInv 20)` (`MR 105`),
   `3/3` add-decl leaf realization (`MR 76 + 98 + 106`), `KeepMetaOnFrame` on `[(216#64, st)]`,
   and `lkDeclPinOn = false` across ALL `10/10` decls of both `bs_kissat_decls` and
   `kissat10MkDecls 20 20`;
3. Concrete `0`-hypothesis formal refutations of `SfKissat10PrefixSemPack` (`kissat10ModeVPrefixInv`
   and `kissat10ExactPrefixInv 20`), `SfMetaIndState7` (`k = 3`), and `LkSfBucket2HookStepLeaf`'s
   `hBodyImp` (`lkAddDeclFullBodySpec → lkEnvAddDeclExtSpec ... SafeSpec`)! -/
theorem nv_modeV_nonInd_wire_master_zero_hyp :
    -- (1) Concrete real-C0 `Γext`, `hCoreVm`, `sfCbOnlyRo_conforms`, & compiled `lk_env_add_decl`:
    (AddDeclCoreExtCompat sfModeVWireExtEnv ∧
      "lk_sf_corevm_exec_cb" ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      CodeSpec.Conforms (sfCbOnlyRo RoState.empty)
        (lkAddDeclIndFullEnv sfModeVWireExtEnv (fun _ => sfBotCodeSpec) (sfCbOnlyRo RoState.empty))
        sfBotCodeSpec ∧
      ∃ m : Mem 64,
        lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => sfBotCodeSpec) RoState.empty
          (0x1000#64, 0#64, 0x2000#64, 9#64, 1#32, 0x3000#64, ()) m
          (fun (rc, ()) m' => rc = 0#32 ∧ m' = m) (fun _ _ _ _ => False)) ∧
    -- (2) Complete `0`-hyp `MR 105` `SfKissat10PrefixSemPackClean`, `3/3` leaves, `kmF`, `noQuot`:
    (SfKissat10PrefixSemPackClean (kissat10ExactPrefixInv 20) ∧
      ((sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_expr_check_structural"
          lkExprCheckStructuralSafeSpec ∧
        (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_update_clean_single"
          lkEnvUpdateCleanSingleSafeSpec ∧
        (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec) ∧
      (∀ rt pool envPtr st hooks ctxRaw opsRaw RoFrame,
        KeepMetaOnFrame rt
          (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
            RoFrame)
          (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])) ∧
      (∀ (idx : Nat) (decl : LkDecl), bs_kissat_decls[idx]? = some decl →
        lkDeclPinOn decl = false) ∧
      (∀ (idx : Nat) (decl : LkDecl), (kissat10MkDecls 20 20)[idx]? = some decl →
        lkDeclPinOn decl = false)) ∧
    -- (3) Concrete `0`-hyp formal obstructions on `MR 103` & `LkSfBucket2HookStepLeaf`:
    ((¬ ∃ GEnvInv, SfKissat10PrefixSemPack kissat10ModeVPrefixInv GEnvInv) ∧
      (¬ ∃ GEnvInv, SfKissat10PrefixSemPack (kissat10ExactPrefixInv 20) GEnvInv) ∧
      (¬ ∃ Msem, SfMetaIndState7 (kissatPrefixBud 20 3) (kissatPrefixBud 20 3)
        (kissatPrefixEnv 20 3) (kissatPrefixOc 3) (kissatPrefixLkEnv 20 3) Msem) ∧
      (¬ ∀ xs m Q,
        lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => sfBotCodeSpec)
          (sfCbOnlyRo RoState.empty) xs m Q (fun _ _ _ _ => False) →
        lkEnvAddDeclExtSpec sfBotCodeSpec lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec xs m Q
          (fun _ _ _ _ => False))) :=
  ⟨⟨sfModeVWireExtEnv_compat, sfModeVWire_corevm_in_rtLive,
    sfCbOnlyRo_conforms (fun _ => sfBotCodeSpec) RoState.empty,
    wit_quotInit1_body_exec⟩,
   ⟨sfKissat10PrefixSemPackClean_uncond,
    wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp.1,
    sfModeVWire_keepMetaOnFrame_st216,
    fun (_ : Nat) _ hAt => sfModeVWire_noQuot_bsKissat hAt,
    fun (_ : Nat) _ hAt => sfModeVWire_noQuot_mkDecls 20 20 hAt⟩,
   ⟨obstruct_sfKissat10PrefixSemPack_kissat10ModeV,
    obstruct_sfKissat10PrefixSemPack_kissat10Exact 20,
    obstruct_sfKissat10PrefixSemPack_meta7_ge3 20 3 (by decide) (by decide),
    obstruct_bucket2_hBodyImp sfModeVWireExtEnv (fun _ => sfBotCodeSpec)
      (sfCbOnlyRo RoState.empty) sfBotCodeSpec
      (fun _ _ _ _ _ _ _ _ h _ => False.elim h)
      (sfCbOnlyRo_conforms (fun _ => sfBotCodeSpec) RoState.empty)⟩⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some ci := env.find? ``nv_modeV_nonInd_wire_master_zero_hyp
    | throwError "missing decl nv_modeV_nonInd_wire_master_zero_hyp"
  if ci.type.isForall then
    throwError "expected 0-hypothesis theorem (isForall = false), got {ci.type}"

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 nv_modeV_nonInd_wire_master_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireWitness
