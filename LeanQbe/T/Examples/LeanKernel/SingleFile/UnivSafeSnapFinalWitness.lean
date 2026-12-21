/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Wave-E6 Final Bucket-1 Convergence Witness
(`SingleFile/UnivSafeSnapFinalWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`, `0` hypotheses verified at compile time with
`isForall = false`!) constructive non-vacuity witness simultaneously firing ALL THREE converged
Wave-E6 stacks (`#83 SafeAddIndGlue` + `#85 SnapSafePrep` + `#91 SafeSnapTcTotal`, transitively
exercising `#64 + #65 + #68 + #76 + #80`) AND our new `UnivSafeSnapFinalBase` +
`UnivSafeSnapFinalTop` convergence builders on concrete real mapped `Mem 64`:

1. **`UnivSafeSnapFinalBase` Compiled Proof-Gate Specs & `sfFinalDeclSpec` on Real `Mem 64`:**
   verifies `sfFinalMvCheckProofSpec_mono`, `sfFinalMvCheckProof_has_compiled`,
   `sfFinalNbCheckProofSpec_mono`, `sfFinalNbCheckProof_has_compiled` on concrete `snapWitRo`,
   executes the exact `sfFinalDeclSpec` body (with `#76`'s real `lkExprCheckStructuralSafeSpec`
   permanently plugged in!) on concrete mapped `snapWitEnvMem` (`rt = 0#64`) AND `snapWitUpEnvMem`
   (`rt = witRtPtr`, `st + 16 ↦ witEnvPtr`, `witEnvPtr + 48 ↦ 0xDEAD#64`), and checks definitional
   (`rfl`) transparency of `sfFinalLeafSlot`, `sfTcCoreTotalSafe_of_tcTotalTerm_and_glue`,
   `sfFinalProofGateSlot_of_compiled`, and `sfSafeSnap3Slots_of_lower_and_updQuot`.
2. **`#83 SafeAddIndGlue` Real Mapped 9-Region `c0MultiHeapMod` `Mem 64`:**
   fires real compiled `lk_env_add_inductive` (in `sfCanonΓ3aIndPre`) plus BOTH real compiled
   `lk_sf_mode_v_check_proof.body` and `lk_sf_nb_check_proof.body` with explicit `prfOk = 1#32`
   ACCEPT!
3. **`#85 SnapSafePrep` Real Mapped `Mem 64` + `15`-Symbol `snapWitRo` + Anti-Vacuity:**
   fires `SfAdOpsRoMatch`, `SfIndOpsRoMatch`, `snapWitEnvMem`, `snapWitTcMem`, unified
   `sfSnapEnvInv`/`sfSnapTcInv`, `SfMvTcInvLocal`, `SfModeVBlobSafeMeta`, plus strict negative
   rejections (`¬ sfSnapEnvInv` at `0#64`, `¬ sfSnapTcInv` with null `ngPfx`).
4. **`#91 SafeSnapTcTotal` (`#65 + #68 + #76 + #80`) Real Mapped `Mem 64`:**
   fires `sfTcTotalTermCompiledEnv` (`AlgExt3b` + `sfMsUnfoldDefSpec`), `#76` real C0
   `lk_expr_check_structural` execution, `#80` `SfTcTotalTermLowerRem` + ALL `4` `tc4` entrypoints
   (`lk_tc_{check,ensure_sort,is_prop,is_def_eq}`), and `#68` Mode-V `SfDeclStepTotalSafe`
   (`nvPosModeVDeclStepSpec 0#32`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open Runtime.Spec Env.Spec TypeChecker.AccelHook TypeChecker.EngineWpState
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.EngineWpFullRec
open Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpCanon FullWpL2Plain NativeBinCb NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivSingleFileModeVWp
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivDeclStepTotalSafeAll
open UnivDeclStepTotalSafeWitnessBase UnivDeclStepTotalSafeWitness
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivAddDeclLeafTotalSafeStructWitness
open UnivTcCicEnvWpInv
open UnivTcTotalTermBase UnivTcTotalTermCore UnivTcTotalTermEnv UnivTcTotalTermInvOps
open UnivTcTotalTermClose UnivTcTotalTermWitness
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeAll UnivModeVTotalSafeWitness
open UnivSafeAddIndGlueBase hiding sfSafeMvTcInv sfSafeMvTcInv_init
open UnivSafeAddIndGlueInd UnivSafeAddIndGlueProofGate
open UnivSafeAddIndGlueWitness
open UnivSafeSnapPrepBase UnivSafeSnapPrepTop UnivSafeSnapPrepWitness
open UnivSafeSnapTcTotalBase UnivSafeSnapTcTotalBridge UnivSafeSnapTcTotalTop
open UnivSafeSnapTcTotalWitness
open UnivSafeSnapFinalBase UnivSafeSnapFinalTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapFinalWitness leaked arch imports: {arch.toList}"

private theorem finalWit_disj_at_of_lt {a b : BitVec 64} {xs ys : List UInt8}
    (hlt : a.toNat + xs.length ≤ b.toNat) (hfit : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff xs a k).mp hk.1
  obtain ⟨j, hj, heq⟩ := (mem_At_iff ys b _).mp hk.2
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

public section

/-! ## Master `0`-Hypothesis (`isForall = false`) Wave-E6 Final Convergence Witness -/

/-- **Wave-E6 `0`-Hypothesis (`isForall = false`) Final Bucket-1 Convergence Witness
(`sfSafeSnapFinal_zero_hyp_witness`):** fires `#83 SafeAddIndGlue` + `#85 SnapSafePrep` +
`#91 SafeSnapTcTotal` + `UnivSafeSnapFinalBase` / `UnivSafeSnapFinalTop` simultaneously on
concrete real mapped `Mem 64`! -/
theorem sfSafeSnapFinal_zero_hyp_witness :
    -- (1) `UnivSafeSnapFinalBase` compiled proof-gate specs (`SpecMono` + `.Has`) & concrete
    --     `sfFinalDeclSpec`-body execution (with `#76` `lkExprCheckStructuralSafeSpec`!) on real
    --     mapped `snapWitEnvMem` and `snapWitUpEnvMem`:
    (let S_triv4 : Spec [i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
     let S_triv3 : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
     let Ψ3bModeV :=
       sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true snapWitRo
     SpecMono (sfFinalMvCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo) ∧
     (foldFnEnv snapWitRo (sfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod) snapWitRo)
       (sfCanonΓSyncPlain lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo)
       [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
       "lk_sf_mode_v_check_proof"
       (sfFinalMvCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo) ∧
     SpecMono (sfFinalNbCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id
       [bvSolveVerifiedBin] snapWitRo) ∧
     (foldFnEnv snapWitRo (lkSfNativeBinsCodeSpec snapWitRo [bvSolveVerifiedBin])
       (sfCanonΓplain lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo) nbPreCbGates).Has
       "lk_sf_nb_check_proof"
       (sfFinalNbCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id
         [bvSolveVerifiedBin] snapWitRo) ∧
     sfCheckDeclHooksInSpec snapWitRo Ψ3bModeV lkExprCheckStructuralSafeSpec S_triv4 S_triv3
       (0#64, 0#64, witStPtr, 9#64, 1#32, 0#64, ()) snapWitEnvMem
       (fun r m' => r.1 = 13#32 ∧ m' = snapWitEnvMem) (fun _ _ _ _ => False) ∧
     sfCheckDeclHooksInSpec snapWitRo Ψ3bModeV lkExprCheckStructuralSafeSpec S_triv4 S_triv3
       (witRtPtr, 0#64, witStPtr, 9#64, 1#32, witBlkPtr + 400#64, ()) snapWitUpEnvMem
       (fun r m' => r.1 = 13#32 ∧ m' = snapWitUpEnvMem) (fun _ _ _ _ => False)) ∧
    -- (2) Definitional (`rfl`) transparency of `sfFinalLeafSlot`, `sfAddIndSafeSlot_of_glue`,
    --     `sfFinalProofGateSlot_of_compiled`, and `sfSafeSnap3Slots_of_lower_and_updQuot`:
    (∀ (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
       (tc4 : SfSnapTc4RecBridge lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true
         snapWitRo witRtPtr)
       (addIndGlue : SfFinalAddIndGlueSlot lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
         id id true snapWitRo witRtPtr)
       (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod snapWitRo) witRtPtr)
       (hModeVHook : SfFinalModeVHookHyp lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
         id id true snapWitRo snapWitRoAddrs updQuot)
       (hMvSafe : SfFinalMvProofSafeHyp lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo
         snapWitRoAddrs.pExec witRtPtr)
       (hNbSafe : SfFinalNbProofSafeHyp lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo witRtPtr),
       let slots := sfSafeSnap3Slots_of_lower_and_updQuot hndRt snapWitRoAddrs tc4 addIndGlue
         updQuot hModeVHook hMvSafe hNbSafe
       slots.declSpec =
         sfFinalDeclSpec lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true snapWitRo
           updQuot ∧
       slots.hLeaf.S_st = lkExprCheckStructuralSafeSpec ∧
       slots.hTcCore.plain = sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue ∧
       slots.hProofGate.S_mvChkPrf =
         sfFinalMvCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo ∧
       slots.hProofGate.S_nbChkPrf =
         sfFinalNbCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id [bvSolveVerifiedBin]
           snapWitRo) ∧
    -- (3) `#83 SafeAddIndGlue` real mapped 9-region `Mem 64` firing compiled
    --     `lk_env_add_inductive`, `lk_sf_mode_v_check_proof.body`, & `lk_sf_nb_check_proof.body`
    --     with explicit `prfOk = 1#32` ACCEPT:
    (∃ (pDecl pSort pSlots : BitVec 64) (m : Mem 64),
       let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
       (∃ (S_ind : Spec [i64, i64, i64, i64, i64] [i32]),
          (sfCanonΓ3aIndPre witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false
            witStepSafeRo).Has "lk_env_add_inductive" S_ind ∧
          S_ind (witRt, 0#64, witEnvRaw, pDecl, pSlots + 40#64, ()) m
            (fun (_, ()) m' =>
              ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
                (innerErr : BitVec 32) (F1 : Mem 64 → Prop),
                UnivDeclStepTotalSafeBase.sfSafeEnvInv st' witEnvRaw ed' ∧
                (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd td'.bag (bagAdd ed'.bag roots))) ⋆
                 td'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ ed'.mem st' witEnvRaw ⋆
                 lkSfCtxMem pSlots witStRaw 0#64 100#64 100#64 innerErr 0#32 ⋆
                 lkSfIndTcOpsMem (pSlots + 40#64) witStepSafeIndAddrs.pWhnf witStepSafeIndAddrs.pInf
                   witStepSafeIndAddrs.pChk witStepSafeIndAddrs.pEs witStepSafeIndAddrs.pEt
                   witStepSafeIndAddrs.pDeq pSlots ⋆ F1) m') (fun _ _ _ _ => False)) ∧
       Func.wpRoInd witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec
         lk_sf_mode_v_check_proof.body (witRt, pSlots + 96#64, pSlots + 240#64, ()) m
         (fun (prfOk, ()) _ => prfOk = 1#32) (fun _ _ _ _ => False) ∧
       Func.wpRoInd witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec
         lk_sf_nb_check_proof.body (witRt, pSlots + 96#64, pSlots + 344#64, ()) m
         (fun (prfOk, ()) _ => prfOk = 1#32) (fun _ _ _ _ => False)) ∧
    -- (4) `#85 SnapSafePrep` concrete 15-symbol `snapWitRo` + mapped `Mem 64` invariants,
    --     `CodeSpec` dispatch (`sf3bAdCode`, `sfCanonΨ1b`, `sfModeVAndNbCodeSpec`), & anti-vacuity:
    (SfAdOpsRoMatch snapWitRo 0x80000#64 0x81000#64 0x82000#64 0x83000#64 0x84000#64 ∧
     SfIndOpsRoMatch snapWitRo 0x85000#64 0x86000#64 0x87000#64 0x88000#64 0x89000#64 0x8A000#64 ∧
     sfSnapEnvInv witSt0 witEnvPtr LkDecodeEnvData.empty ∧
     LkDecodeEnvData.empty.mem witSt0 witEnvPtr snapWitEnvMem ∧
     sfSnapTcInv witSt0 witStPtr witEnvPtr
       (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvPtr 0#64)) ∧
     (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvPtr 0#64)).mem
       witSt0 witStPtr witRtPtr 0#64 witEnvPtr snapWitTcMem ∧
     SfMvTcInvLocal witRtPtr witBlkPtr sfSnapTcInv ∧
     SfModeVBlobSafeMeta witMvBlob ∧
     (¬ sfSnapEnvInv witSt0 0#64 LkDecodeEnvData.empty) ∧
     (¬ sfSnapTcInv witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 0#64 0#64))) ∧
    -- (5) `#91 SafeSnapTcTotal` (`#65 + #68 + #76 + #80`) real mapped `Mem 64` firing
    --     `SfSnapTcInv`, real `sfMsInvOps_compiled`, `#76` real C0 `lk_expr_check_structural`,
    --     ALL `4` `#80` `tc4` entrypoints, & `#68` Mode-V `nvPosModeV`:
    (let Γcomp := sfTcTotalTermCompiledEnv sfMissCodeSpecEnv
     (Γcomp.Has "lk_expr_instantiate_lparams"
        UnivTcTotalTermAlgExt3b.lkExprInstantiateLParamsMsSpec ∧
      Γcomp.Has "lk_tc_unfold_definition" sfMsUnfoldDefSpec) ∧
     (∃ (e : BitVec 64) (st : DecodeSt) (rest : Bag) (F : Mem 64 → Prop) (m : Mem 64),
        witLeafStructRealC0Γ "lk_expr_check_structural" [i64, i64] [i32] (witRt, e, ()) m
          (fun (_, ()) m' => (lkDecodeModel.inv witRt st rest ⋆ F) m') (fun _ _ _ _ => False)) ∧
     (∃ (Γext : Env) (cfg : SfTcMemSafeCfg) (m0 : Mem 64) (pLp pSort pPropPi : BitVec 64),
        SfTcTotalTermLowerRem cfg sfMissCodeSpecEnv Γext ∧
        Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_check.body
          (cfg.tc, pPropPi, pLp, ()) m0 (fun _ _ => True) (fun _ _ _ _ => False) ∧
        Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_ensure_sort.body
          (cfg.tc, pSort, 0#64, ()) m0 (fun _ _ => True) (fun _ _ _ _ => False) ∧
        Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_is_prop.body
          (cfg.tc, pSort, ()) m0 (fun _ _ => True) (fun _ _ _ _ => False) ∧
        Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_is_def_eq.body
          (cfg.tc, pSort, pPropPi, ()) m0 (fun _ _ => True) (fun _ _ _ _ => False)) ∧
     SfDeclStepTotalSafe (nvPosModeVDeclStepSpec 0#32) (fun _ => True)
       UnivModeVTotalSafeBase.sfSafeEnvInv sfSafeMvTcInv
       (sfModeVRootsBag 1#64 1#64 0#64 0#64 0#64 0#64 [witPinTuple])
       witRtPtr (witBlkPtr + 400#64)
       (lkDecodeModeVBlkInv sfSafeMvTcInv witRtPtr witBlkPtr 1#64 1#64 0#64 0#64 0#64 0#64
         witPinsPtr 1#64 0x90000#64 0x91000#64 [witPinTuple] witMvBlob)
       (fun q => q = witBlkPtr ∨ q = witPinsPtr)) := by
  -- Exercise all headline `UnivSafeSnapFinalTop` builders in typechecking scope:
  let _ := @sfSnapPlainStepSafeHyp_of_lower_and_updQuot
  let _ := @sfSnapModeVStepSafeHyp_of_lower_and_updQuot
  let _ := @sfSnapKissatAccelCb_of_compiled
  let _ := @lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_domChecked
  let _ := @lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked
  -- Pull `#83`, `#85`, and `#91` zero-hypothesis mapped-`Mem 64` witnesses:
  obtain ⟨pDecl, pSort, pSlots, _, m83, ⟨S_ind, hIndHas, hIndRun⟩, _, _, hMvAcc, hNbAcc⟩ :=
    nv_safeAddIndGlue_zero_hyp
  obtain ⟨hAdRo, hIndRo, _, _, _, hEnv85, hEnvMem85, hTc85, hTcMem85, _, hMvLoc85, hBlob85, _,
    hNegEnv85, hNegTc85⟩ := snapWit_roAddrs_and_invariants_zeroHyp
  have _ := snapWit_sf3bAdCode_and_checkDeclHooks_zeroHyp
  obtain ⟨_, _, ⟨e76, st76, rest76, F76, m76, _, hExec76⟩,
    ⟨hAlg80, Γext80, cfg80, _, _, m80, pLp80, pSort80, pPropPi80,
      hRem80, _, hChk80, hEs80, hIp80, hDeq80⟩, hMv91⟩ := sfSafeSnapTcTotal_zero_hyp_witness
  -- Build Conjunct (1): compiled proof-gate specs + real mapped-`Mem 64` `sfFinalDeclSpec` runs:
  have hDeclNull :
      sfCheckDeclHooksInSpec snapWitRo
        (sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true snapWitRo)
        lkExprCheckStructuralSafeSpec (fun _ m Q _ => Q (0#32, ()) m)
        (fun _ m Q _ => Q (0#32, ()) m)
        (0#64, 0#64, witStPtr, 9#64, 1#32, 0#64, ()) snapWitEnvMem
        (fun r m' => r.1 = 13#32 ∧ m' = snapWitEnvMem) (fun _ _ _ _ => False) := by
    dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec]
    rw [ite_eq_left (Or.inl rfl)]
    exact ⟨rfl, rfl⟩
  have hDeclUp :
      sfCheckDeclHooksInSpec snapWitRo
        (sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true snapWitRo)
        lkExprCheckStructuralSafeSpec (fun _ m Q _ => Q (0#32, ()) m)
        (fun _ m Q _ => Q (0#32, ()) m)
        (witRtPtr, 0#64, witStPtr, 9#64, 1#32, witBlkPtr + 400#64, ()) snapWitUpEnvMem
        (fun r m' => r.1 = 13#32 ∧ m' = snapWitUpEnvMem) (fun _ _ _ _ => False) := by
    dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec]
    rw [ite_eq_right (by decide : ¬ (witRtPtr = 0#64 ∨ witStPtr = 0#64))]
    have hDisj : ((Int.toBytes 8 witEnvPtr.toInt).At (witStPtr + 16#64)).inter
        ((Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)) = ∅ := by
      have h1 := finalWit_disj_at_of_lt (a := witEnvPtr + 48#64) (b := witStPtr + 16#64)
        (xs := Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt)
        (ys := Int.toBytes 8 witEnvPtr.toInt) (by decide) (by decide)
      refine ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun k hk => ?_
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      exact ExtHashMap.eq_empty_iff_forall_not_mem.mp h1 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)
    have hMem : (cell64 (witStPtr + 16#64) witEnvPtr ⋆
        (if witEnvPtr = 0#64 then emp else cell64 (witEnvPtr + 48#64) 0xDEAD#64) ⋆ emp)
        snapWitUpEnvMem := by
      rw [ite_eq_right (by decide : witEnvPtr ≠ 0#64), sep_emp]
      exact sep_iff.mpr ⟨_, _, rfl, hDisj, rfl, rfl⟩
    refine ⟨witEnvPtr, 0xDEAD#64, emp, hMem, ?_⟩
    rw [ite_eq_left (Or.inr (Or.inr (by decide : (0xDEAD#64 : BitVec 64) ≠ 0#64)))]
    exact ⟨rfl, rfl⟩
  refine ⟨⟨sfFinalMvCheckProofSpec_mono lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo,
      sfFinalMvCheckProof_has_compiled lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo,
      sfFinalNbCheckProofSpec_mono lkSfRtLiveMod lkSfTcEngineSccMod id
        [bvSolveVerifiedBin] snapWitRo,
      sfFinalNbCheckProof_has_compiled lkSfRtLiveMod lkSfTcEngineSccMod id
        [bvSolveVerifiedBin] snapWitRo,
      hDeclNull, hDeclUp⟩,
    fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨pDecl, pSort, pSlots, m83,
      ⟨S_ind, hIndHas, hIndRun⟩,
      wpRoInd_mono (fun _ _ ⟨_, _, _, _, _, hOk, _⟩ => hOk) (fun _ _ _ _ h => h) _ m83 hMvAcc,
      wpRoInd_mono (fun _ _ ⟨_, _, _, _, _, hOk, _⟩ => hOk) (fun _ _ _ _ h => h) _ m83 hNbAcc⟩,
    ⟨hAdRo, hIndRo, hEnv85, hEnvMem85, hTc85, hTcMem85, hMvLoc85, hBlob85, hNegEnv85, hNegTc85⟩,
    ⟨hAlg80, ⟨e76, st76, rest76, F76, m76, hExec76⟩,
      ⟨Γext80, cfg80, m80, pLp80, pSort80, pPropPi80, hRem80,
        wp_mono (fun _ _ _ => trivial) (fun _ _ _ _ h => h) _ m80 hChk80,
        wp_mono (fun _ _ _ => trivial) (fun _ _ _ _ h => h) _ m80 hEs80,
        wp_mono (fun _ _ _ => trivial) (fun _ _ _ _ h => h) _ m80 hIp80,
        wp_mono (fun _ _ _ => trivial) (fun _ _ _ _ h => h) _ m80 hDeq80⟩,
      hMv91⟩⟩

end

/-! ## Compile-Time `isForall = false` (`0`-Hyp) & `#assert_std3` Verification Gates -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfSafeSnapFinal_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 sfSafeSnapFinal_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalWitness
