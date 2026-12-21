/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapReachMpzTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Wave-E6 Parametric Reachable-MPZ Convergence Witness
(`SingleFile/UnivSafeSnapReachMpzWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` hypotheses verified at
compile time with `isForall = false`!) constructive non-vacuity witnesses exercising BOTH the
parametric `invMs` lift in `UnivSafeSnapReachMpzTop` AND real compiled
`lk_env_update_clean_single` (`UnivLeafUpdQuotSafeUpd`) inside `sfCanonΓL1 lkSfRtLiveMod`:

1. **`wit_lkHeapMpzBoundReach_strictly_weaker_than_wf` (`0`-hyp, `isForall = false`):**
   constructs a concrete `LkHeapMap` containing a live reachable `.ctor` at `0x2000#64` AND an
   unreachable `0x0FFFFFFF`-limb orphaned `.mpz` at `0x4000#64` proving
   `LkHeapMpzBoundReach H roots ∧ ¬ LkHeapMpzBoundWf H`!
2. **`wit_reachMpz_updCleanSingle_zero_hyp` (`0`-hyp, `isForall = false`):**
   executes real compiled `lk_env_update_clean_single` inside `sfCanonΓL1 lkSfRtLiveMod
   witStepSafeRo` on concrete mapped `Mem 64` via `sfCanonΓL1_has_env_update_clean_single_safe`
   + `lkEnvUpdateCleanSingleSafeSpec_hUpdSafe`, matching `sfUpdQuotSlot_of_quot` /
   `sfReachMpzLeafSlot`.
3. **`sfSafeSnapReachMpz_zero_hyp_witness` (`0`-hyp, `isForall = false`):**
   simultaneously fires:
   - concrete real-`Mem 64` execution of `sfReachMpzDeclSpec`'s body (with BOTH
     `lkExprCheckStructuralSafeSpec` AND `lkEnvUpdateCleanSingleSafeSpec` permanently plugged in!)
     on `snapWitEnvMem` and `snapWitUpEnvMem`;
   - definitional (`rfl`) transparency of `sfUpdQuotSlot_of_quot`, `sfReachMpzLeafSlot`,
     `sfSnapTc4ReachMpzBridge_of_recBridge`, `sfTcCoreTotalSafe_of_reachMpz_and_glue`, and
     `sfSafeSnap3Slots_of_reachMpz_and_quot` for arbitrary parametric `invMs : SfSnapTcCfg →
     Ix → SfTcMemSafeInvPred`;
   - real compiled `lk_env_update_clean_single` execution inside `sfCanonΓL1 lkSfRtLiveMod
     witStepSafeRo`;
   - strict separation `LkHeapMpzBoundReach H roots ∧ ¬ LkHeapMpzBoundWf H`; and
   - real mapped-`Mem 64` execution across `UnivSafeSnapFinalWitness` (`lk_env_add_inductive`,
     `lk_sf_mode_v_check_proof`, `lk_sf_nb_check_proof` with `prfOk = 1#32` ACCEPT,
     `lk_expr_check_structural`, ALL `4` `tc4` entrypoints, and Mode-V `SfDeclStepTotalSafe`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapReachMpzWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridgeGcdPow
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Spec Env.ProofsDecl Env.ProofsEnvMut Env.QuotProofs Env.Std3CleanCacheWp Env.AddDeclProofs
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkCps lkCps_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineWpFullRec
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
open UnivTcCicEnvWpInv
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv UnivTcTotalTermClose UnivTcTotalTermWitness
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeAddDeclHelpers UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open UnivDeclStepTotalSafeWitnessBase UnivDeclStepTotalSafeWitness
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivAddDeclLeafTotalSafeStructWitness
open UnivLeafUpdQuotSafeUpd UnivLeafUpdQuotSafeUpdWitness
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVTotalSafeCb UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivModeVTotalSafeWitness
open UnivSafeAddIndGlueBase hiding sfSafeMvTcInv sfSafeMvTcInv_init
open UnivSafeAddIndGlueInd UnivSafeAddIndGlueProofGate UnivSafeAddIndGlueWitness
open UnivSafeSnapPrepBase UnivSafeSnapPrepTop UnivSafeSnapPrepWitness
open UnivSafeSnapTcTotalBase UnivSafeSnapTcTotalBridge UnivSafeSnapTcTotalTop
open UnivSafeSnapTcTotalWitness
open UnivSafeSnapFinalBase UnivSafeSnapFinalTop UnivSafeSnapFinalWitness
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
    throwError "SingleFile.UnivSafeSnapReachMpzWitness leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem reachWit_disj_at_of_lt {a b : BitVec 64} {xs ys : List UInt8}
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

/-! ## 1. Strict Separation Witness (`LkHeapMpzBoundReach ∧ ¬ LkHeapMpzBoundWf`) -/

/-- **Zero-Hypothesis (`isForall = false`) Reachable-Only MPZ Separation Witness:**
exhibits a concrete `LkHeapMap` containing a live reachable `.ctor` at `0x2000#64` together with
an unreachable `lkMaxMpzLimbs`-limb (`0x0FFFFFFF`) orphaned `.mpz` at `0x4000#64`, proving
`LkHeapMpzBoundReach H roots ∧ ¬ LkHeapMpzBoundWf H`! -/
theorem wit_lkHeapMpzBoundReach_strictly_weaker_than_wf :
    ∃ (H : LkHeapMap) (roots : BitVec 64 → Prop),
      HeapReach H roots 0x2000#64 ∧
      ¬ HeapReach H roots 0x4000#64 ∧
      LkHeapMpzBoundReach H roots ∧
      ¬ LkHeapMpzBoundWf H := by
  let liveObj : LkHeapObj := ⟨lkMkCtorHdr 0 0 0, 16, .ctor [] []⟩
  let orphanMpz : LkHeapObj :=
    ⟨lkMkMpzHdr, 24, .mpz (BitVec.ofNat 32 lkMaxMpzLimbs) (BitVec.ofNat 32 lkMaxMpzLimbs)
      0x5000#64 (List.replicate lkMaxMpzLimbs 1#64) (lkMaxMpzLimbs * 8)⟩
  let H : LkHeapMap := fun p =>
    if p = 0x2000#64 then some liveObj
    else if p = 0x4000#64 then some orphanMpz
    else none
  let roots : BitVec 64 → Prop := fun p => p = 0x2000#64
  have hReachOnly : ∀ q, HeapReach H roots q → q = 0x2000#64 := by
    intro q hr
    induction hr with
    | root hr0 => exact hr0
    | step _ hedge ih =>
      subst ih
      rcases hedge with ⟨tag, objs, sc, ⟨_, _, hCtor⟩, hmem⟩ | ⟨elems, ⟨_, _, hArr⟩, _⟩
      · rcases hCtor with ⟨e, he, _, _, hpay⟩ | ⟨po, hpo, _⟩
        · dsimp only [H] at he; rw [ite_eq_left rfl] at he; cases he; cases hpay; cases hmem
        · simp [LkPersistMap.empty] at hpo
      · rcases hArr with ⟨e, arrCap, he, _, hpay⟩ | ⟨po, arrCap, pad, hpo, _⟩
        · dsimp only [H] at he; rw [ite_eq_left rfl] at he; cases he; cases hpay
        · simp [LkPersistMap.empty] at hpo
  have hNe : (0x4000#64 : BitVec 64) ≠ 0x2000#64 := by decide
  refine ⟨H, roots, TwoZoneReach.root rfl, fun hr => hNe (hReachOnly _ hr), ?_, ?_⟩
  · refine ⟨fun p o a s d ls c hr hp hpay => ?_, fun p o a s d ls c hp hpay => ?_⟩
    · have hpEq := hReachOnly p hr
      subst hpEq
      dsimp only [H] at hp; rw [ite_eq_left rfl] at hp; cases hp; cases hpay
    · dsimp only [H] at hp
      by_cases h2 : p = 0x2000#64
      · rw [ite_eq_left h2] at hp; cases hp; cases hpay
      · rw [ite_eq_right h2] at hp
        by_cases h4 : p = 0x4000#64
        · rw [ite_eq_left h4] at hp; cases hp; cases hpay
          simp [List.length_replicate]
        · rw [ite_eq_right h4] at hp; cases hp
  · intro hwf
    have h4 : H 0x4000#64 = some orphanMpz := by
      dsimp only [H]; rw [ite_eq_right hNe, ite_eq_left rfl]
    have hlt := hwf 0x4000#64 orphanMpz _ _ _ _ _ h4 rfl
    simp [List.length_replicate] at hlt

/-! ## 2. Real Compiled `lk_env_update_clean_single` in `sfCanonΓL1 lkSfRtLiveMod` -/

/-- **Zero-Hypothesis (`isForall = false`) Real-C0 `lk_env_update_clean_single` Witness:**
executes real compiled `lk_env_update_clean_single` inside `sfCanonΓL1 lkSfRtLiveMod
witStepSafeRo` on concrete finite mapped `Mem 64` via
`sfCanonΓL1_has_env_update_clean_single_safe` and `lkEnvUpdateCleanSingleSafeSpec_hUpdSafe`,
matching `sfUpdQuotSlot_of_quot` / `sfReachMpzLeafSlot`! -/
theorem wit_reachMpz_updCleanSingle_zero_hyp :
    (sfCanonΓL1 lkSfRtLiveMod witStepSafeRo).Has
      "lk_env_update_clean_single" lkEnvUpdateCleanSingleSafeSpec ∧
    ∃ (ci : BitVec 64) (ciV : LkConstInfo) (st : DecodeSt) (rest : Bag)
      (d : LkDecodeEnvData) (F : Mem 64 → Prop) (m : Mem 64),
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st witEnvRaw d ∧
      LiveCInfoIn st.1 ci ciV ∧
      (lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F) m ∧
      sfCanonΓL1 lkSfRtLiveMod witStepSafeRo "lk_env_update_clean_single"
        [i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, ci, ()) m
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeEnvData),
            LkDecodePreservesReach st st' rest (fun q => q = witEnvRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
            UnivDeclStepTotalSafeBase.sfSafeEnvInv st' witEnvRaw d' ∧
            (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd d'.bag rest)) ⋆
             d'.mem st' witEnvRaw ⋆ F) m')
        (fun _ _ _ _ => False) :=
  ⟨sfCanonΓL1_has_env_update_clean_single_safe witStepSafeRo wit_lkSfRtLiveMod_nodup,
   wit_env_update_clean_single_hUpdSafe_zero_hyp⟩

/-! ## 3. Master `0`-Hypothesis (`isForall = false`) Parametric Reachable-MPZ Convergence Witness -/

/-- **Wave-E6 `0`-Hypothesis (`isForall = false`) Parametric Reachable-MPZ Convergence Witness
(`sfSafeSnapReachMpz_zero_hyp_witness`):** exercises simultaneously on concrete real mapped
`Mem 64`:
1. `sfReachMpzDeclSpec`'s body (with BOTH `lkExprCheckStructuralSafeSpec` AND
   `lkEnvUpdateCleanSingleSafeSpec` permanently plugged in!) on `snapWitEnvMem` and
   `snapWitUpEnvMem`;
2. definitional (`rfl`) transparency of `sfUpdQuotSlot_of_quot`, `sfReachMpzLeafSlot`,
   `sfSnapTc4ReachMpzBridge_of_recBridge`, `sfTcCoreTotalSafe_of_reachMpz_and_glue`, and
   `sfSafeSnap3Slots_of_reachMpz_and_quot` for arbitrary parametric `invMs : SfSnapTcCfg →
   Ix → SfTcMemSafeInvPred`;
3. real compiled `lk_env_update_clean_single` execution inside `sfCanonΓL1 lkSfRtLiveMod
   witStepSafeRo`;
4. strict separation `LkHeapMpzBoundReach H roots ∧ ¬ LkHeapMpzBoundWf H`; and
5. concrete real-`Mem 64` execution of `lk_env_add_inductive`, `lk_sf_mode_v_check_proof`,
   `lk_sf_nb_check_proof` (`prfOk = 1#32`), `lk_expr_check_structural`, ALL `4` `tc4`
   entrypoints, and Mode-V `SfDeclStepTotalSafe` via `sfSafeSnapFinal_zero_hyp_witness`! -/
theorem sfSafeSnapReachMpz_zero_hyp_witness :
    -- (1) Concrete real-`Mem 64` execution of `sfReachMpzDeclSpec`'s body with BOTH
    --     `lkExprCheckStructuralSafeSpec` AND `lkEnvUpdateCleanSingleSafeSpec` plugged in:
    (let S_triv3 : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
     let Ψ3bModeV :=
       sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true snapWitRo
     sfCheckDeclHooksInSpec snapWitRo Ψ3bModeV
       lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec S_triv3
       (0#64, 0#64, witStPtr, 9#64, 1#32, 0#64, ()) snapWitEnvMem
       (fun r m' => r.1 = 13#32 ∧ m' = snapWitEnvMem) (fun _ _ _ _ => False) ∧
     sfCheckDeclHooksInSpec snapWitRo Ψ3bModeV
       lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec S_triv3
       (witRtPtr, 0#64, witStPtr, 9#64, 1#32, witBlkPtr + 400#64, ()) snapWitUpEnvMem
       (fun r m' => r.1 = 13#32 ∧ m' = snapWitUpEnvMem) (fun _ _ _ _ => False)) ∧
    -- (2) Definitional (`rfl`) transparency of parametric `invMs` + `quot`-only convergence
    --     builders (`sfUpdQuotSlot_of_quot`, `sfReachMpzLeafSlot`,
    --     `sfTcCoreTotalSafe_of_reachMpz_and_glue`, `sfSafeSnap3Slots_of_reachMpz_and_quot`):
    (∀ (Ix : Type) (invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred)
       (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
       (tc4 : SfSnapTc4ReachMpzBridge invMs lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
         id id true snapWitRo witRtPtr)
       (tc4Rec : SfSnapTc4RecBridge lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
         id id true snapWitRo witRtPtr)
       (addIndGlue : SfFinalAddIndGlueSlot lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
         id id true snapWitRo witRtPtr)
       (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod snapWitRo) witRtPtr)
       (hModeVHook : SfReachMpzModeVHookHyp lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
         id id true snapWitRo snapWitRoAddrs quot)
       (hMvSafe : SfFinalMvProofSafeHyp lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo
         snapWitRoAddrs.pExec witRtPtr)
       (hNbSafe : SfFinalNbProofSafeHyp lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo witRtPtr),
       let slots := sfSafeSnap3Slots_of_reachMpz_and_quot hndRt snapWitRoAddrs tc4 addIndGlue
         quot hModeVHook hMvSafe hNbSafe
       (sfUpdQuotSlot_of_quot snapWitRo hndRt quot).S_upd = lkEnvUpdateCleanSingleSafeSpec ∧
       (sfReachMpzLeafSlot snapWitRo hndRt quot).S_upd = lkEnvUpdateCleanSingleSafeSpec ∧
       (sfSnapTc4ReachMpzBridge_of_recBridge tc4Rec).Γext = tc4Rec.Γext ∧
       slots.declSpec =
         sfReachMpzDeclSpec lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true
           snapWitRo quot ∧
       slots.hLeaf.S_st = lkExprCheckStructuralSafeSpec ∧
       slots.hLeaf.S_upd = lkEnvUpdateCleanSingleSafeSpec ∧
       slots.hLeaf.S_quot = quot.S_quot ∧
       slots.hTcCore.plain = sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue ∧
       slots.hProofGate.S_mvChkPrf =
         sfFinalMvCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo ∧
       slots.hProofGate.S_nbChkPrf =
         sfFinalNbCheckProofSpec lkSfRtLiveMod lkSfTcEngineSccMod id [bvSolveVerifiedBin]
           snapWitRo) ∧
    -- (3) Real compiled `lk_env_update_clean_single` inside `sfCanonΓL1 lkSfRtLiveMod`:
    ((sfCanonΓL1 lkSfRtLiveMod witStepSafeRo).Has
       "lk_env_update_clean_single" lkEnvUpdateCleanSingleSafeSpec ∧
     ∃ (ci : BitVec 64) (ciV : LkConstInfo) (st : DecodeSt) (rest : Bag)
       (d : LkDecodeEnvData) (F : Mem 64 → Prop) (m : Mem 64),
       UnivDeclStepTotalSafeBase.sfSafeEnvInv st witEnvRaw d ∧
       LiveCInfoIn st.1 ci ciV ∧
       (lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F) m ∧
       sfCanonΓL1 lkSfRtLiveMod witStepSafeRo "lk_env_update_clean_single"
         [i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, ci, ()) m
         (fun (_, ()) m' =>
           ∃ (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeEnvData),
             LkDecodePreservesReach st st' rest (fun q => q = witEnvRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
             UnivDeclStepTotalSafeBase.sfSafeEnvInv st' witEnvRaw d' ∧
             (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd d'.bag rest)) ⋆
              d'.mem st' witEnvRaw ⋆ F) m')
         (fun _ _ _ _ => False)) ∧
    -- (4) Strict separation `LkHeapMpzBoundReach H roots ∧ ¬ LkHeapMpzBoundWf H`:
    (∃ (H : LkHeapMap) (roots : BitVec 64 → Prop),
       HeapReach H roots 0x2000#64 ∧ ¬ HeapReach H roots 0x4000#64 ∧
       LkHeapMpzBoundReach H roots ∧ ¬ LkHeapMpzBoundWf H) ∧
    -- (5) Concrete real-`Mem 64` execution of compiled `lk_env_add_inductive`, proof gates
    --     (`prfOk = 1#32`), `lk_expr_check_structural`, ALL `4` `tc4` entrypoints, & Mode-V:
    ((∃ (pDecl pSort pSlots : BitVec 64) (m : Mem 64),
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
  -- Exercise all headline `UnivSafeSnapReachMpzTop` builders in typechecking scope:
  let _ := @sfSnapTc4ReachMpzBridge_of_direct
  let _ := @sfSnapTc4ReachMpzBridge_of_recBridge
  let _ := @sfTcCoreTotalSafe_of_reachMpz_and_addInd
  let _ := @sfTcCoreTotalSafe_of_reachMpz_and_glue
  let _ := @sfReachMpzMvCheckProofSpec_total_safe_of_tc_and_glue
  let _ := @sfReachMpzNbCheckProofSpec_total_safe_of_tc_and_glue
  let _ := @sfSnapPlainStepSafeHyp_of_reachMpz_and_quot
  let _ := @sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot
  let _ := @sfSnapModeVStepSafeHyp_of_reachMpz_and_quot
  let _ := @sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot
  let _ := @lk_sf_check_arena_native_modeV_hbody_reachMpz_domChecked
  let _ := @lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_domChecked
  let _ := @lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_and_kissat_domChecked
  have hDeclNull :
      sfCheckDeclHooksInSpec snapWitRo
        (sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true snapWitRo)
        lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec
        (fun _ m Q _ => Q (0#32, ()) m)
        (0#64, 0#64, witStPtr, 9#64, 1#32, 0#64, ()) snapWitEnvMem
        (fun r m' => r.1 = 13#32 ∧ m' = snapWitEnvMem) (fun _ _ _ _ => False) := by
    dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec]
    rw [ite_eq_left (Or.inl rfl)]
    exact ⟨rfl, rfl⟩
  have hDeclUp :
      sfCheckDeclHooksInSpec snapWitRo
        (sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true snapWitRo)
        lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec
        (fun _ m Q _ => Q (0#32, ()) m)
        (witRtPtr, 0#64, witStPtr, 9#64, 1#32, witBlkPtr + 400#64, ()) snapWitUpEnvMem
        (fun r m' => r.1 = 13#32 ∧ m' = snapWitUpEnvMem) (fun _ _ _ _ => False) := by
    dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec]
    rw [ite_eq_right (by decide : ¬ (witRtPtr = 0#64 ∨ witStPtr = 0#64))]
    have hDisj : ((Int.toBytes 8 witEnvPtr.toInt).At (witStPtr + 16#64)).inter
        ((Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)) = ∅ := by
      have h1 := reachWit_disj_at_of_lt (a := witEnvPtr + 48#64) (b := witStPtr + 16#64)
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
  obtain ⟨_, _, h83, _, ⟨_, h76, hTc4, hMv91⟩⟩ := sfSafeSnapFinal_zero_hyp_witness
  exact ⟨⟨hDeclNull, hDeclUp⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    wit_reachMpz_updCleanSingle_zero_hyp,
    wit_lkHeapMpzBoundReach_strictly_weaker_than_wf,
    ⟨h83, h76, hTc4, hMv91⟩⟩

end

/-! ## Compile-Time `isForall = false` (`0`-Hyp) & `#assert_std3` Verification Gates -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_lkHeapMpzBoundReach_strictly_weaker_than_wf,
             ``wit_reachMpz_updCleanSingle_zero_hyp,
             ``sfSafeSnapReachMpz_zero_hyp_witness] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 wit_lkHeapMpzBoundReach_strictly_weaker_than_wf
#assert_std3 wit_reachMpz_updCleanSingle_zero_hyp
#assert_std3 sfSafeSnapReachMpz_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapReachMpzWitness
