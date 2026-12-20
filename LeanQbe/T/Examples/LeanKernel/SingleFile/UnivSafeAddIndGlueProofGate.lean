/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBuilders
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
# Bridge 2: Total Memory-Safe Termination of Mode-V & NativeBin Proof Gates (`werr0 := 0#32`)
(`SingleFile/UnivSafeAddIndGlueProofGate`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 Bridge 2
proving total memory-safe termination (`XPost := False`) of BOTH:
- **`lk_sf_mode_v_check_proof`** (`SingleFile/Wp2.lean`), and
- **`lk_sf_nb_check_proof`** (`SingleFile/NativeBinWpCore.lean`),

cleanly parameterized over `#65`'s `SfTcCoreTotalSafe` (plus post-check `tc` reuse contract
`SfDeqAfterChkSafe`) and `SfExprEqualTotalSafe`!

**CRITICAL ALIGNMENT (`SF-E5-ModeVSafe` Round-3):**
Initial `whnf_ctx->last_err` is pinned directly to **`werr0 := 0#32`** (matching real C0 behavior
where `lk_sf_mode_v_check_proof` and `lk_sf_nb_check_proof` never clear a pre-existing nonzero
`last_err` on accept), unconditionally proving **`prfOk ≠ 0#32 → werr' = 0#32`** across both
fast-path hits (`lk_env_const_proof_fastpath ≠ 0#32`) and full TC accepts (`lk_tc_is_def_eq = 1`),
while every OOM/reject path cleanly propagates `LK_WHNF_ERR_OOM = 1#32` (on OOM) or leaves `0#32`
(on non-OOM rejection) with zero heap leaks! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueProofGate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 NativeBinCb NativeBinWpCore
open FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBaseWp UnivSafeAddIndGlueBuilders
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeAddIndGlueProofGate leaked arch imports: {arch.toList}"

private theorem proofGate_finish_after_free
    {rt wctx envP blk expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {envData : LkDecodeEnvData} {st stA : DecodeSt} {roots exA : Bag}
    {tdA : LkDecodeTcStateData} {F : Mem 64 → Prop} {mA : Mem 64} {Q : Post [i32]}
    (retOk errOut : BitVec 32)
    (hp0A : LkDecodePreservesReach st stA roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF))
    (hEnvA : sfSafeEnvInv stA envP envData) (hTcA : sfSafeTcInv stA blk envP tdA)
    (hmA : (lkDecodeModel.inv rt stA (bagAdd (bagSingle expTy)
        (bagAdd exA (bagAdd envData.bag (bagAdd tdA.bag roots)))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆
      tdA.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆ F) mA)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envP envData → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F) m' →
      Q (prfOk, ()) m') :
    (if retOk = 0#32 then
       sfPropOomToWctx wctx errOut mA fun m11 =>
         lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m12 => Q (0#32, ()) m12) m11
     else lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m12 => Q (1#32, ()) m12) mA) := by
  let W (we : BitVec 32) := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
    fuel0 we uc pi cpi cenv cver
  by_cases hret0 : retOk = 0#32
  · rw [ite_eq_left hret0]
    refine sfPropOomToWctx_from_zero (by fperm hmA) fun m11 hm11 => ?_
    refine ⟨stA, bagAdd exA (bagAdd envData.bag (bagAdd tdA.bag roots)),
      W (if errOut = 15#32 then 1#32 else 0#32) ⋆ tdA.mem stA blk rt 0#64 envP ⋆
      envData.mem stA envP ⋆ F, by fperm hm11, fun _ stB exB mB hpB hleB hmB => ?_⟩
    have hwfB : LkHeapWf stB.1 := (lkDecodeInv_to_twoZoneExt_rc hmB).2.2.1
    have hpBOn := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hpB
    have hEnvB := sfSafeEnvInv_preserve hEnvA
      (hpBOn.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwfB
    have hMvB := sfSafeMvTcInv_preserve (sfSafeTcInv_to_sfSafeMvTcInv hEnvA.1 hTcA)
      (hpBOn.mono (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) fun _ h => h)
    have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hpB.2)
      (by fperm hmB)
    have h2 := sep_mono (fun _ => tcMem_mono_gl (d := tdA) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := envP) hpB.2) (by fperm h1)
    have hpAB : LkDecodePreservesReach stA stB roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
      ⟨hpBOn.mono (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) fun _ _ => trivial,
       fun p o hp ho => hleB p o
         (heapReach_mono_roots (fun _ hq =>
           bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho⟩
    have hbf : bagAdd exB (bagAdd exA (bagAdd envData.bag (bagAdd tdA.bag roots))) =
        bagAdd (bagAdd exB exA) (bagAdd envData.bag (bagAdd tdA.bag roots)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hbf] at h2
    exact hQ 0#32 (if errOut = 15#32 then 1#32 else 0#32) stB (bagAdd exB exA) tdA envP mB
      (hp0A.trans hpAB) hEnvB hMvB (fun h => absurd rfl h) (by fperm h2)
  · rw [ite_eq_right hret0]
    refine ⟨stA, bagAdd exA (bagAdd envData.bag (bagAdd tdA.bag roots)),
      W 0#32 ⋆ tdA.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆ F,
      by fperm hmA, fun _ stB exB mB hpB hleB hmB => ?_⟩
    have hwfB : LkHeapWf stB.1 := (lkDecodeInv_to_twoZoneExt_rc hmB).2.2.1
    have hpBOn := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hpB
    have hEnvB := sfSafeEnvInv_preserve hEnvA
      (hpBOn.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwfB
    have hMvB := sfSafeMvTcInv_preserve (sfSafeTcInv_to_sfSafeMvTcInv hEnvA.1 hTcA)
      (hpBOn.mono (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) fun _ h => h)
    have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hpB.2)
      (by fperm hmB)
    have h2 := sep_mono (fun _ => tcMem_mono_gl (d := tdA) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := envP) hpB.2) (by fperm h1)
    have hpAB : LkDecodePreservesReach stA stB roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
      ⟨hpBOn.mono (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) fun _ _ => trivial,
       fun p o hp ho => hleB p o
         (heapReach_mono_roots (fun _ hq =>
           bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho⟩
    have hbf : bagAdd exB (bagAdd exA (bagAdd envData.bag (bagAdd tdA.bag roots))) =
        bagAdd (bagAdd exB exA) (bagAdd envData.bag (bagAdd tdA.bag roots)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hbf] at h2
    exact hQ 1#32 0#32 stB (bagAdd exB exA) tdA envP mB (hp0A.trans hpAB)
      hEnvB hMvB (fun _ => rfl) (by fperm h2)

private theorem proofGate_teardown_tc_step
    {rt wctx envP blk tcRaw lh ln lp : BitVec 64} {ds er : BitVec 32}
    {lps' rd' mrd' fuel' : BitVec 64} {err' pad' : BitVec 32}
    {de1 de2 dnm hooks' nms' expTy : BitVec 64} {tcCap : Nat}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st stA : DecodeSt} {roots exA : Bag} {F : Mem 64 → Prop} {mA : Mem 64} {Q : Post [i32]}
    (retOk errOut : BitVec 32) (htcNe : tcRaw ≠ 0#64) (hge120 : 120 ≤ tcCap)
    (hliveTc : lkDecodeModel.rawLive stA tcRaw 120 tcCap)
    (hp0A : LkDecodePreservesReach st stA roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF))
    (hEnvA : sfSafeEnvInv stA envP envData) (hTcA : sfSafeTcInv stA blk envP td)
    (hmA : (lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
        (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
      sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆
      td.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆ F) mA)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envP envData → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m1 =>
      lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m2 =>
        if retOk = 0#32 then
          sfPropOomToWctx wctx errOut m2 fun m3 =>
            lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m4 => Q (0#32, ()) m4) m3
        else lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m3 => Q (1#32, ()) m3) m2) m1) mA := by
  let W := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
    fuel0 0#32 uc pi cpi cenv cver
  have hTcBase : ∀ mTc, sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad'
      de1 de2 dnm hooks' nms' mTc → tcRaw ∈ mTc := fun mTc hmTc => by
    unfold sfTcMem at hmTc
    exact sep_mem_of_left (by fperm hmTc : (cell64 tcRaw blk ⋆ _) mTc) fun _ => cell64_mem_base
  have hNeTcOfDisj : ∀ q, (q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) → q ≠ tcRaw := by
    intro q hq heq; subst heq
    have hsp : (sfTcMem q blk lh ln lp ds er lps' rd' mrd' fuel' err' pad'
        de1 de2 dnm hooks' nms' ⋆
        (td.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆ F ⋆
         lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
           (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
         lkDecodeModel.rawSlack q 120 tcCap ⋆ W)) mA := by fperm hmA
    obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp hsp
    have h1m : q ∈ m1 := hTcBase m1 h1
    have h2m : q ∈ m2 := by
      rcases hq with rfl | rfl | hF
      · exact sep_mem_of_left (by fperm h2 : (td.mem stA q rt 0#64 envP ⋆
          (envData.mem stA envP ⋆ F ⋆
           lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
             (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
           lkDecodeModel.rawSlack q 120 tcCap ⋆ W)) m2)
          fun _ hT => LkDecodeTcStateData.mem_base hT
      · exact sep_mem_of_left (by fperm h2 : (envData.mem stA q ⋆
          (td.mem stA blk rt 0#64 q ⋆ F ⋆
           lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
             (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
           lkDecodeModel.rawSlack q 120 tcCap ⋆ W)) m2)
          fun _ hE => lkDecodeEnvData_mem_base_gl hE
      · exact sep_mem_of_left (by fperm h2 : (F ⋆
          (td.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆
           lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
             (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
           lkDecodeModel.rawSlack q 120 tcCap ⋆ W)) m2) hF
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd q)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1m, h2m⟩)
  have hDisj := lkDecode_td_env_ne_of_disj (blk := tcRaw) hEnvA
    (R_blk := sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad'
      de1 de2 dnm hooks' nms')
    (R_rest := lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
      (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W ⋆ F)
    hTcBase (by fperm hmA)
  have hCellBlk : (lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
      (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
      sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 blk rt ⋆
      (W ⋆ envData.mem stA envP ⋆ F ⋆
       (cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) envP ⋆
        lkNameGenMem (blk + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem stA (blk + 40#64) ⋆ td.c1.mem stA (blk + 64#64) ⋆
        td.c2.mem stA (blk + 88#64) ⋆ td.c3.mem stA (blk + 112#64) ⋆
        td.c4.mem stA (blk + 136#64) ⋆ td.s0.mem stA (blk + 160#64) ⋆
        td.s1.mem stA (blk + 184#64) ⋆ cell64 (blk + 208#64) td.envVer))) mA := by
    unfold LkDecodeTcStateData.mem at hmA; fperm hmA
  refine sfSafeTc_destFree_step htcNe hge120 hliveTc hCellBlk fun stB exB mB hpB hmB => ?_
  have hwfB : LkHeapWf stB.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmB)).2.2.1
  have hEnvB := sfSafeEnvInv_preserve hEnvA
    (hpB.1.mono (K1 := fun _ => False) (fun _ hq => by dsimp only [bagAdd]; omega)
      fun _ h => False.elim h) hwfB
  have hTcB := sfSafeTcInv_preserve hTcA
    (hpB.1.mono (K1 := fun _ => False) (fun _ hq => by dsimp only [bagAdd]; omega)
      fun _ h => False.elim h)
  have hmBr : (td.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆
      (lkDecodeModel.inv rt stB (bagAdd exB (bagAdd (bagSingle expTy)
        (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆ W ⋆ F)) mB := by
    unfold LkDecodeTcStateData.mem; fperm hmB
  have ⟨hTdM, hEnvM⟩ := lkDecode_td_env_mono_of_raw
    (rt := rt) (pool := 0#64) (envRaw := envP) (stRaw := blk)
    (Keep := fun q => q ≠ tcRaw) hpB.1.2 hDisj
  have hmB1 := sep_mono hTdM (by fperm hmBr : (td.mem stA blk rt 0#64 envP ⋆ _) mB)
  have hmBUp := sep_mono hEnvM (by fperm hmB1 : (envData.mem stA envP ⋆ _) mB)
  have hbf : bagAdd exB (bagAdd (bagSingle expTy)
      (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots)))) =
      bagAdd (bagSingle expTy) (bagAdd (bagAdd exB exA)
        (bagAdd envData.bag (bagAdd td.bag roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbf] at hmBUp
  have hpAB : LkDecodePreservesReach stA stB roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hpB.mono (fun _ hq => by dsimp only [bagAdd]; omega) hNeTcOfDisj
  exact proofGate_finish_after_free retOk errOut (hp0A.trans hpAB) hEnvB hTcB
    (by fperm hmBUp) hQ

private theorem lkEnvConstProofFastpathSpec_mono_pg {S_eq : Spec [i64, i64, i64, i64] [i32]}
    (hEqM : ScSpecMono S_eq) :
    SpecMono (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec
      (lkCinfoCValFieldSpec 1) (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq) := by
  rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine scCps_mono lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨
      et0 = 0#64 ∨ (et0 &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine scCps_mono (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
    dsimp only [lkObjTagSpec] at h ⊢
    by_cases hsc : isTaggedScalar p = true
    · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
    h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases ht4 : tg ≠ 4#32; · rw [ite_eq_left ht4] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht4] at h2 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hu1 : us ≠ 1#64; · rw [ite_eq_left hu1] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hu1] at h3 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h3 fun ⟨c, ⟨⟩⟩ m4 h4 => ?_
  refine scCps_mono lkEnvFindCleanCinfoSpec_mono h4 fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_
  dsimp only at h5 ⊢
  by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right hci] at h5 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_
  dsimp only at h6 ⊢
  by_cases hl1 : lps ≠ 1#64; · rw [ite_eq_left hl1] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right hl1] at h6 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h6 fun ⟨cty, ⟨⟩⟩ m7 h7 => ?_
  refine scCps_mono lkScFastAppLitEqRoSpec_mono h7 fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_
  dsimp only at h8 ⊢
  by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hfe] at h8 ⊢
  by_cases hrt0 : rt0 = 0#64; · rw [ite_eq_left hrt0] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hrt0] at h8 ⊢
  exact scCps_mono hEqM h8 fun ⟨eq, ⟨⟩⟩ m9 h9 => hi _ _ h9

public section

/-! ## 1. Post-Check TC Reuse Contract & Shared Proof-Gate Core (`werr0 := 0#32`) -/

/-- Post-`lk_tc_check` reuse contract for `lk_tc_is_def_eq`: `lk_sf_mode_v_check_proof` and
`lk_sf_nb_check_proof` reuse the same `LkTypeChecker` `tcRaw` directly after `lk_tc_check`
returns `err = 0#32 ∧ infTy ≠ 0#64`! Discharged trivially by any TC total-safety theorem from
`SF-E5-TcTotalTerm` where `lk_tc_is_def_eq` accepts arbitrary clean (`err = 0#32`) `sfTcMem`! -/
@[expose] def SfDeqAfterChkSafe (S_deq : Spec [i64, i64, i64] [i32]) (rt : BitVec 64) : Prop :=
  ∀ {envRaw stRaw tcRaw lh ln lp : BitVec 64} {ds er : BitVec 32}
    {lps' rd' mrd' fuel' : BitVec 64} {pad' : BitVec 32}
    {de1 de2 dnm hooks' nms' t s : BitVec 64}
    {tV sV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    rt ≠ 0#64 → tcRaw ≠ 0#64 →
    sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
    LiveExprIn st.1 t tV → LiveExprIn st.1 s sV →
    HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) t →
    HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) s →
    (lkDecodeModel.inv rt st
        (bagAdd (bagOfTcTmp lh de1 de2 dnm) (bagAdd td.bag (bagAdd envData.bag rest))) ⋆
     sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' 0#32 pad' de1 de2 dnm hooks' nms' ⋆
     td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
    (∀ (r : BitVec 32) (lh2 ln2 lp2 : BitVec 64) (ds2 er2 : BitVec 32)
        (lps2 rd2 mrd2 fuel2 : BitVec 64) (err2 pad2 : BitVec 32)
        (de12 de22 dnm2 hooks2 nms2 : BitVec 64)
        (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
            (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
       sfTcMem tcRaw stRaw lh2 ln2 lp2 ds2 er2 lps2 rd2 mrd2 fuel2 err2 pad2
         de12 de22 dnm2 hooks2 nms2 ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      Q (r, ()) m') →
    S_deq (tcRaw, t, s, ()) m Q (fun _ _ _ _ => False)

/-- Shared post-`expTy` total-safety proof for BOTH `lk_sf_mode_v_check_proof` and
`lk_sf_nb_check_proof` with **`werr0 := 0#32`**, covering ALL 6 exit paths! -/
theorem sfProofGatePostExp_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx cbCtx trBuf proofOff envP blk mvEnv mrd fl proofE expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {proofExpr : LkExpr} {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envP envData)
    (hMvTc : sfSafeMvTcInv st blk mvEnv mvTc)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hExp : expTy ≠ 0#64 → ∃ expE : LkExpr, LiveExprIn st.1 expTy expE)
    (hCtxCells : ∀ mx, F mx →
      (∃ Rp, (cell64 (trBuf + proofOff) proofE ⋆ Rp) mx) ∧
      (∃ Rs, (cell64 cbCtx blk ⋆ Rs) mx) ∧
      (∃ Rm, (cell64 (cbCtx + 80#64) mrd ⋆ cell64 (cbCtx + 88#64) fl ⋆ Rm) mx))
    (hm : (lkDecodeModel.inv rt st
        (bagAdd (bagOfOptPtr expTy) (bagAdd envData.bag (bagAdd mvTc.bag roots))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envP envData → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F) m' →
      Q (prfOk, ()) m') :
    (if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m fun m5 => Q (0#32, ()) m5
     else ∃ (proofE4 : BitVec 64) (Rp4 : Mem 64 → Prop),
       (cell64 (trBuf + proofOff) proofE4 ⋆ Rp4) m ∧
       lkCps (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
           (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
         (rt, 0#64, envP, proofE4, expTy, ()) (fun (fp, ()) m4b =>
         if fp ≠ 0#32 then
           lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m4c => Q (1#32, ()) m4c) m4b
         else ∃ (tcSt4 : BitVec 64) (Rs4 : Mem 64 → Prop),
           (cell64 cbCtx tcSt4 ⋆ Rs4) m4b ∧
           lkCps (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) (tcSt4, envP, ()) (fun () m5 =>
           lkCps c0MheapMallocSpec (rt, 120#64, ()) (fun (tcRaw, ()) m6 =>
             if tcRaw = 0#64 then
               sfPropOomToWctx wctx 15#32 m6 fun m7 =>
                 lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m8 => Q (0#32, ()) m8) m7
             else ∃ (mrd6 fl6 : BitVec 64) (Rm6 : Mem 64 → Prop),
               (cell64 (cbCtx + 80#64) mrd6 ⋆ cell64 (cbCtx + 88#64) fl6 ⋆ Rm6) m6 ∧
               lkCps lkTcInitSpec (tcRaw, tcSt4, 1#32, mrd6, fl6, 0#64, ()) (fun () m7 =>
                 ∃ (proofE7 : BitVec 64) (Rp7 : Mem 64 → Prop),
                   (cell64 (trBuf + proofOff) proofE7 ⋆ Rp7) m7 ∧
                 lkCps core.S_tcCheck (tcRaw, proofE7, 1#64, ()) (fun (infTy, ()) m8 =>
                   ∃ (chkErr : BitVec 32) (Rc8 : Mem 64 → Prop),
                     (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc8) m8 ∧
                     if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                       let kFail (m8b : Mem 64) : Prop :=
                         lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m9 =>
                         lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m10 =>
                           sfPropOomToWctx wctx chkErr m10 fun m11 =>
                             lkCps lkDecReachSpec (rt, expTy, ())
                               (fun _ m12 => Q (0#32, ()) m12) m11) m9) m8b
                       if infTy ≠ 0#64 then
                         lkCps lkDecReachSpec (rt, infTy, ()) (fun _ m8b => kFail m8b) m8
                       else kFail m8
                     else lkCps core.S_tcIsDefEq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m9 =>
                       ∃ (deqErr : BitVec 32) (Rd9 : Mem 64 → Prop),
                         (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd9) m9 ∧
                       lkCps lkDecReachSpec (rt, infTy, ()) (fun _ m10 =>
                       lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m11 =>
                       lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m12 =>
                         if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                           sfPropOomToWctx wctx deqErr m12 fun m13 =>
                             lkCps lkDecReachSpec (rt, expTy, ())
                               (fun _ m14 => Q (0#32, ()) m14) m13
                         else lkCps lkDecReachSpec (rt, expTy, ())
                           (fun _ m13 => Q (1#32, ()) m13) m12)
                         m11) m10) m9) m8) m7) m6) m5) m4b) m) := by
  let W (we : BitVec 32) := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
    fuel0 we uc pi cpi cenv cver
  have hLiftF : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (F ⋆ P) mx →
      (∃ Rp, (cell64 (trBuf + proofOff) proofE ⋆ Rp) mx) ∧
      (∃ Rs, (cell64 cbCtx blk ⋆ Rs) mx) ∧
      (∃ Rm, (cell64 (cbCtx + 80#64) mrd ⋆ cell64 (cbCtx + 88#64) fl ⋆ Rm) mx) := by
    intro P mx hmx
    obtain ⟨mF, mP, hu, hd, hF, _⟩ := sep_iff.mp hmx
    obtain ⟨⟨Rp, h1⟩, ⟨Rs, h2⟩, ⟨Rm, h3⟩⟩ := hCtxCells mF hF
    exact ⟨⟨Rp ⋆ Eq mP, by have t := sep_iff.mpr ⟨mF, mP, hu, hd, h1, rfl⟩; fperm t⟩,
      ⟨Rs ⋆ Eq mP, by have t := sep_iff.mpr ⟨mF, mP, hu, hd, h2, rfl⟩; fperm t⟩,
      ⟨Rm ⋆ Eq mP, by have t := sep_iff.mpr ⟨mF, mP, hu, hd, h3, rfl⟩; fperm t⟩⟩
  -- Branch 1: `expTy = 0#64` (OOM) -> sets `werr' := 1#32`, returns `0#32`!
  by_cases hex0 : expTy = 0#64
  · rw [ite_eq_left hex0]
    rw [hex0] at hm; unfold bagOfOptPtr at hm; rw [ite_eq_left rfl, bagAdd_empty_left] at hm
    refine sfPropOomToWctx_from_zero (by fperm hm) fun m5 hm5 => ?_
    simp only [↓reduceIte] at hm5
    exact hQ 0#32 1#32 st bagEmpty mvTc mvEnv m5 (LkDecodePreservesReach.refl _ _ _)
      hEnv hMvTc (fun h => absurd rfl h) (by rw [bagAdd_empty_left]; fperm hm5)
  rw [ite_eq_right hex0]
  have hboExp : bagOfOptPtr expTy = bagSingle expTy := by unfold bagOfOptPtr; rw [ite_eq_right hex0]
  rw [hboExp] at hm
  obtain ⟨expE, hExpLive⟩ := hExp hex0
  obtain ⟨⟨Rp4, hmP4⟩, _, _⟩ := hLiftF (by fperm hm : (F ⋆ _) m)
  refine ⟨proofE, Rp4, hmP4, ?_⟩
  -- Branch 2: `lk_env_const_proof_fastpath(rt, 0, envP, proofE, expTy)`
  have hBagFp : bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag roots)) =
      bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd mvTc.bag roots)) := by
    funext q; dsimp only [bagAdd]; omega
  refine lkEnvConstProofFastpath_total_safe hEqSafe hrtNe hEnv hPrf hExpLive
    (F := W 0#32 ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F) (by rw [← hBagFp]; fperm hm)
    fun fp m4b hm4b => ?_
  dsimp only
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp]
    have hBagDec : bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd mvTc.bag roots)) =
        bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag roots)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBagDec] at hm4b
    refine ⟨st, bagAdd envData.bag (bagAdd mvTc.bag roots),
      W 0#32 ⋆ envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F,
      by fperm hm4b, fun _ st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
    have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc hm1).2.2.1
    have hp1On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp1
    have hEnv1 := sfSafeEnvInv_preserve hEnv
      (hp1On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h) hwf1
    have hMvTc1 := sfSafeMvTcInv_preserve hMvTc
      (hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h)
    have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp1.2)
      (by fperm hm1)
    have h2 := sep_mono (fun _ => tcMem_mono_gl (d := mvTc) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := mvEnv) hp1.2) (by fperm h1)
    exact hQ 1#32 0#32 st1 ex1 mvTc mvEnv m1
      ⟨hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) fun _ _ => trivial,
       fun p o hp ho => hle1 p o
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho⟩
      hEnv1 hMvTc1 (fun _ => rfl) (by fperm h2)
  rw [ite_eq_right hfp]
  obtain ⟨_, ⟨Rs4, hmS4⟩, _⟩ := hLiftF (by fperm hm4b : (F ⋆ _) m4b)
  refine ⟨blk, Rs4, hmS4, ?_⟩
  have hBagSync : bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd mvTc.bag roots)) =
      bagAdd mvTc.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) roots)) := by
    funext q; dsimp only [bagAdd]; omega
  -- Step 3: `lk_sf_sync_ctx_env(blk, envP)`
  refine sfSafeTc_syncCtxEnv_anyEnv_step hEnv (sfSafeMvTcInv_to_sfSafeTcInv hMvTc)
    (F := W 0#32 ⋆ F) (by rw [← hBagSync]; fperm hm4b)
    fun st5 ex5 td5 m5 hp5 hle5 hVer5 hEnv5 hTc5 hMv5 hm5 => ?_
  have hBagM5 : bagAdd ex5 (bagAdd td5.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) roots))) =
      bagAdd td5.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex5 roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBagM5] at hm5
  -- Step 4: `c0_mheap_malloc(rt, 120)`
  refine lkDecodeInv_mheap_malloc_eqH (sz := 120#64) (by decide) (by fperm hm5)
    (fun st6 m6 hH6 hp6 hm6 => by
      rw [ite_eq_left rfl]
      have hwf6 : LkHeapWf st6.1 := (lkDecodeInv_to_twoZoneExt_rc hm6).2.2.1
      have hp6On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp6
      have hEnv6 := sfSafeEnvInv_preserve hEnv5
        (hp6On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwf6
      have hTc6 := sfSafeTcInv_preserve hTc5
        (hp6On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h)
      have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp6.2)
        (by fperm hm6)
      have h2 := sep_mono (fun _ => tcMem_mono_gl (d := td5) (stRaw := blk) (rt := rt)
        (pool := 0#64) (envRaw := envP) hp6.2) (by fperm h1)
      have hb6 : bagAdd td5.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex5 roots))) =
          bagAdd (bagSingle expTy) (bagAdd ex5 (bagAdd envData.bag (bagAdd td5.bag roots))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb6] at h2
      have hp06_1 : LkDecodePreservesOn st st6 roots
          (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
        ((LkDecodePreservesOn.of_preservesRoots hp5).mono
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) fun _ _ => trivial).trans
        (hp6On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right hq)))) fun _ _ => trivial)
      have hp06_2 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st6.1 := by
        rw [hH6]; exact fun p o hp ho => hle5 p o
          (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
      have hfin := proofGate_finish_after_free 0#32 15#32 ⟨hp06_1, hp06_2⟩ hEnv6 hTc6
        (by fperm h2) hQ
      simpa only [↓reduceIte] using hfin)
    fun tcRaw st6 tcCap m6 htcNe hH6 hp6 hliveTc _ hm6 => ?_
  dsimp only; rw [ite_eq_right htcNe]
  have hwf6 : LkHeapWf st6.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm6)).2.2.1
  have hp6On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp6
  have hEnv6 := sfSafeEnvInv_preserve hEnv5
    (hp6On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwf6
  have hTc6 := sfSafeTcInv_preserve hTc5
    (hp6On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h)
  have hm6Up : (lkDecodeModel.inv rt st6
      (bagAdd td5.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex5 roots)))) ⋆
      region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td5.mem st6 blk rt 0#64 envP ⋆ envData.mem st6 envP ⋆ W 0#32 ⋆ F) m6 := by
    change (lkDecodeModel.inv rt st6 _ ⋆ region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      (td5.mem st5 blk rt 0#64 envP ⋆ (envData.mem st5 envP ⋆ (W 0#32 ⋆ F)))) m6 at hm6
    have h1 := sep_mono (fun _ => tcMem_mono_gl (d := td5) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := envP) hp6.2) (by fperm hm6)
    have h2 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp6.2)
      (by fperm h1)
    fperm h2
  obtain ⟨_, _, ⟨Rm6, hRm6⟩⟩ := hLiftF (by fperm hm6Up : (F ⋆ _) m6)
  refine ⟨mrd, fl, Rm6, hRm6, ?_⟩
  -- Step 5: `lk_tc_init` + `core.hChkSafe`
  dsimp only [lkCps, lkTcInitSpec]
  refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hm6Up; fperm hm6Up, fun m7 hm7 => ?_⟩
  have hm7' : (lkDecodeModel.inv rt st6
      (bagAdd td5.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex5 roots)))) ⋆
      sfTcMem tcRaw blk 1#64 0#64 0#64 1#32 0#32 0#64 0#64
        (if mrd = 0#64 then 4096#64 else mrd) (if fl = 0#64 then 100000000#64 else fl)
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td5.mem st6 blk rt 0#64 envP ⋆ envData.mem st6 envP ⋆
      (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F)) m7 := by
    unfold LkDecodeTcStateData.mem sfTcMem sfLocalCtxMem sfKernelDiagMem
    unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm7; fperm hm7
  obtain ⟨⟨Rp7, hmP7⟩, _, _⟩ := hLiftF (by fperm hm7' : (F ⋆ _) m7)
  refine ⟨proofE, Rp7, hmP7, ?_⟩
  let rest7 := bagAdd (bagSingle 1#64) (bagAdd (bagSingle expTy) (bagAdd ex5 roots))
  have hm7Sc : (lkDecodeModel.inv rt st6 (bagAdd td5.bag (bagAdd envData.bag rest7)) ⋆
      sfTcMem tcRaw blk 1#64 0#64 0#64 1#32 0#32 0#64 0#64
        (if mrd = 0#64 then 4096#64 else mrd) (if fl = 0#64 then 100000000#64 else fl)
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td5.mem st6 blk rt 0#64 envP ⋆ envData.mem st6 envP ⋆
      (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F)) m7 := by
    have hsc := lkDecodeInv_add_scalar1 (by fperm hm7' : (lkDecodeModel.inv rt st6 _ ⋆ _) m7)
    have hb : bagAdd (bagSingle 1#64)
        (bagAdd td5.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex5 roots)))) =
        bagAdd td5.bag (bagAdd envData.bag rest7) := by funext q; dsimp only [rest7, bagAdd]; omega
    rw [hb] at hsc; fperm hsc
  have hLe06 :
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q)) st.1 st6.1 := by
    rw [hH6]; exact fun p o hp ho => hle5 p o
      (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho
  have hPrf6 : LiveExprIn st6.1 proofE proofExpr :=
    liveExprIn_mono_on hLe06 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRPrf hPrf
  have hRPrf6 : HeapReach st6.1 (fun q => 0 < bagAdd envData.bag rest7 q) proofE :=
    heapReach_mono_roots (fun _ hq => by dsimp only [rest7, bagAdd] at hq ⊢; omega)
      (lkHeapLeOn_reach_mono hLe06 hRPrf)
  have hLps1 : LiveLpsIn st6.1 1#64 [] := rfl
  have hRLps1 : HeapReach st6.1 (fun q => 0 < bagAdd envData.bag rest7 q) 1#64 :=
    TwoZoneReach.root (by dsimp only [rest7, bagAdd, bagSingle]; simp; omega)
  have hp06R : LkDecodePreservesReach st st6 roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨((LkDecodePreservesOn.of_preservesRoots hp5).mono
        (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) fun _ _ => trivial).trans
      (hp6On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right hq)))) fun _ _ => trivial),
     fun p o hp ho => hLe06 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho⟩
  refine core.hChkSafe hrtNe htcNe hEnv6 hTc6 hVer5 hPrf6 hLps1 hRPrf6 hRLps1 hm7Sc
    fun infTy lh ln lp ds er lps' rd' mrd' fuel' chkErr pad' de1 de2 dnm hooks' nms'
      st8 ex8 td8 m8 hp8 hEnv8 hTc8 hInfLive hm8 => ?_
  have hliveTc8 : lkDecodeModel.rawLive st8 tcRaw 120 tcCap :=
    hp8.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc
  have hSubKeep : ∀ q, (q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      (q = tcRaw ∨ q = blk ∨ q = envP ∨
       ∀ mF, (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F) mF → q ∈ mF) := fun q hq => by
    rcases hq with rfl | rfl | hF
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr fun _ hmF =>
        sep_mem_of_left (by fperm hmF : (F ⋆ (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32)) _)
          hF))
  have hp68R : LkDecodePreservesReach st6 st8 roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hp8.mono (fun _ hq => by dsimp only [rest7, bagAdd]; omega) hSubKeep
  have hp08R := hp06R.trans hp68R
  refine ⟨chkErr, _, by unfold sfTcMem sfKernelDiagMem at hm8; fperm hm8, ?_⟩
  by_cases hfail : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left hfail]
    have hb8 : bagAdd ex8 (bagAdd (bagOfOptPtr infTy) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
        (bagAdd td8.bag (bagAdd envData.bag rest7)))) =
        bagAdd (bagOfOptPtr infTy) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex8 (bagAdd (bagSingle 1#64) ex5))
            (bagAdd envData.bag (bagAdd td8.bag roots))))) := by
      funext q; dsimp only [rest7, bagAdd]; omega
    rw [hb8] at hm8
    refine dec_opt_reach_step (by fperm hm8 :
      (lkDecodeModel.inv rt st8 (bagAdd (bagOfOptPtr infTy) _) ⋆ _) m8)
      fun st8b ex8b m8b hp8b hle8b hm8b => ?_
    have hwf8b : LkHeapWf st8b.1 := (lkDecodeInv_to_twoZoneExt_rc hm8b).2.2.1
    have hp8bOn := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp8b
    have hEnv8b := sfSafeEnvInv_preserve hEnv8
      (hp8bOn.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h) hwf8b
    have hTc8b := sfSafeTcInv_preserve hTc8
      (hp8bOn.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
    have hliveTc8b : lkDecodeModel.rawLive st8b tcRaw 120 tcCap := hp8b.2 _ _ _ hliveTc8
    have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp8b.2)
      (by fperm hm8b)
    have hm8bUp := sep_mono (fun _ => tcMem_mono_gl (d := td8) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := envP) hp8b.2) (by fperm h1)
    have hb8b : bagAdd ex8b (bagAdd (bagOfTcTmp lh de1 de2 dnm)
        (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex8 (bagAdd (bagSingle 1#64) ex5))
          (bagAdd envData.bag (bagAdd td8.bag roots))))) =
        bagAdd (bagOfTcTmp lh de1 de2 dnm) (bagAdd (bagSingle expTy)
          (bagAdd (bagAdd ex8b (bagAdd ex8 (bagAdd (bagSingle 1#64) ex5)))
            (bagAdd envData.bag (bagAdd td8.bag roots)))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb8b] at hm8bUp
    have hp88b : LkDecodePreservesReach st8 st8b roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
      ⟨hp8bOn.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ _ => trivial,
       fun p o hp ho => hle8b p o
         (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd]; omega) hp) ho⟩
    have htd := proofGate_teardown_tc_step 0#32 chkErr htcNe hliveTc.2.2.1 hliveTc8b
      (hp08R.trans hp88b) hEnv8b hTc8b (by fperm hm8bUp) hQ
    exact lkCps_mono lkTcDestroyExtSpec_mono htd fun () m1 h1 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h1 fun () m2 h2 => by
        simpa only [lkCps, ↓reduceIte] using h2
  rw [ite_eq_right hfail]
  have ⟨hinfNe, hchk0N⟩ := not_or.mp hfail
  have hchk0 : chkErr = 0#32 := Classical.not_not.mp hchk0N; subst hchk0
  obtain ⟨infE, hInfE⟩ := hInfLive ⟨rfl, hinfNe⟩
  have hboInf : bagOfOptPtr infTy = bagSingle infTy := by
    unfold bagOfOptPtr; rw [ite_eq_right hinfNe]
  rw [hboInf] at hm8
  let rest8 := bagAdd ex8 (bagAdd (bagSingle infTy) rest7)
  have hExp8 : LiveExprIn st8.1 expTy expE := by
    have h1 := hp5.1 expTy (.expr expE) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos expTy)))
      ⟨hex0, hExpLive⟩
    have h2 := hp6.1 expTy (.expr expE)
      (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos expTy)))) h1
    have h3 := hp8.1.1 expTy (.expr expE)
      (by dsimp only [rest7, bagAdd, bagSingle]; simp; omega) h2
    exact h3.2
  have hRInf8 : HeapReach st8.1 (fun q => 0 < bagAdd envData.bag rest8 q) infTy :=
    TwoZoneReach.root (by dsimp only [rest8, bagAdd, bagSingle]; simp; omega)
  have hRExp8 : HeapReach st8.1 (fun q => 0 < bagAdd envData.bag rest8 q) expTy :=
    TwoZoneReach.root (by dsimp only [rest8, rest7, bagAdd, bagSingle]; simp; omega)
  have hBag8 : bagAdd ex8 (bagAdd (bagSingle infTy) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
      (bagAdd td8.bag (bagAdd envData.bag rest7)))) =
      bagAdd (bagOfTcTmp lh de1 de2 dnm) (bagAdd td8.bag (bagAdd envData.bag rest8)) := by
    funext q; dsimp only [rest8, bagAdd]; omega
  rw [hBag8] at hm8
  refine hDeqPost hrtNe htcNe hEnv8 hTc8 hInfE hExp8 hRInf8 hRExp8 hm8
    fun deq lh2 ln2 lp2 ds2 er2 lps2 rd2 mrd2 fuel2 deqErr pad2 de12 de22 dnm2 hooks2 nms2
      st9 ex9 td9 m9 hp9 hEnv9 hTc9 hm9 => ?_
  have hliveTc9 : lkDecodeModel.rawLive st9 tcRaw 120 tcCap :=
    hp9.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc8
  have hp89R : LkDecodePreservesReach st8 st9 roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hp9.mono (fun _ hq => by dsimp only [rest8, rest7, bagAdd]; omega) hSubKeep
  have hp09R := hp08R.trans hp89R
  refine ⟨deqErr, _, by unfold sfTcMem sfKernelDiagMem at hm9; fperm hm9, ?_⟩
  have hb9 : bagAdd ex9 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
      (bagAdd td9.bag (bagAdd envData.bag rest8))) =
      bagAdd (bagSingle infTy) (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
        (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd (bagSingle 1#64) ex5)))
          (bagAdd envData.bag (bagAdd td9.bag roots))))) := by
    funext q; dsimp only [rest8, rest7, bagAdd]; omega
  rw [hb9] at hm9
  refine ⟨st9, bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
      (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd (bagSingle 1#64) ex5)))
        (bagAdd envData.bag (bagAdd td9.bag roots)))),
    sfTcMem tcRaw blk lh2 ln2 lp2 ds2 er2 lps2 rd2 mrd2 fuel2 deqErr pad2
      de12 de22 dnm2 hooks2 nms2 ⋆ td9.mem st9 blk rt 0#64 envP ⋆ envData.mem st9 envP ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F,
    by fperm hm9, fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_⟩
  have hwf10 : LkHeapWf st10.1 := (lkDecodeInv_to_twoZoneExt_rc hm10).2.2.1
  have hp10On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp10
  have hEnv10 := sfSafeEnvInv_preserve hEnv9
    (hp10On.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h) hwf10
  have hTc10 := sfSafeTcInv_preserve hTc9
    (hp10On.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
  have hliveTc10 : lkDecodeModel.rawLive st10 tcRaw 120 tcCap := hp10.2 _ _ _ hliveTc9
  have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp10.2)
    (by fperm hm10)
  have hm10Up := sep_mono (fun _ => tcMem_mono_gl (d := td9) (stRaw := blk) (rt := rt)
    (pool := 0#64) (envRaw := envP) hp10.2) (by fperm h1)
  have hb10 : bagAdd ex10 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
      (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd (bagSingle 1#64) ex5)))
        (bagAdd envData.bag (bagAdd td9.bag roots))))) =
      bagAdd (bagOfTcTmp lh2 de12 de22 dnm2) (bagAdd (bagSingle expTy)
        (bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd (bagSingle 1#64) ex5))))
          (bagAdd envData.bag (bagAdd td9.bag roots)))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb10] at hm10Up
  have hp910 : LkDecodePreservesReach st9 st10 roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨hp10On.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ _ => trivial,
     fun p o hp ho => hle10 p o
       (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd]; omega) hp) ho⟩
  by_cases hbadDeq : deq ≠ 1#32 ∨ deqErr ≠ 0#32
  · have htd := proofGate_teardown_tc_step 0#32 deqErr htcNe hliveTc.2.2.1 hliveTc10
      (hp09R.trans hp910) hEnv10 hTc10 (by fperm hm10Up) hQ
    exact lkCps_mono lkTcDestroyExtSpec_mono htd fun () m1 h1 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h1 fun () m2 h2 => by
        rw [ite_eq_left hbadDeq]; simpa only [lkCps, ↓reduceIte] using h2
  · have htd := proofGate_teardown_tc_step 1#32 0#32 htcNe hliveTc.2.2.1 hliveTc10
      (hp09R.trans hp910) hEnv10 hTc10 (by fperm hm10Up) hQ
    exact lkCps_mono lkTcDestroyExtSpec_mono htd fun () m1 h1 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h1 fun () m2 h2 => by
        rw [ite_eq_right hbadDeq]
        simpa only [lkCps, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte] using h2

/-! ## 2. Mode-V & NativeBin Proof-Gate Capstones (`werr0 := 0#32`, Spec & Compiled) -/

/-- **Total Memory-Safe Termination of `lk_sf_mode_v_check_proof` (`werr0 := 0#32`)**
matching `SF-E5-ModeVSafe` Round-3 `SfModeVCheckProofSafe`! -/
theorem lkSfModeVCheckProofSpec_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx envP blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {k32 p32 : BitVec 32} {pN iN sL fu pf : BitVec 64} {mctx : BitVec 64}
    {cwE csE proofExpr : LkExpr} {progNat inBufNat : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envP envData)
    (hMvTc : sfSafeMvTcInv st blk mvEnv mvTc)
    (hCw : cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cw)
    (hCs : cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cs)
    (hProg : LiveNatIn st.1 pN progNat) (hIn : LiveNatIn st.1 iN inBufNat)
    (hPrf : LiveExprIn st.1 pf proofExpr)
    (hRPn : HeapReach st.1 (fun q => 0 < roots q) pN)
    (hRIn : HeapReach st.1 (fun q => 0 < roots q) iN)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) pf)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
           lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envP envData → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' pN (.nat progNat) ∧
        lkDecodeModel.den st' iN (.nat inBufNat)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkSfModeVCheckProofSpec
      (lkSfMkExpectedCsTypeSpec
        (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
          lkNatFromU64ReachSpec lkExprMkAppReachSpec)
        lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
      core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec
      (rt, wctx, mctx, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfModeVCheckProofSpec, lkCps]
  refine ⟨envP, trig, _,
    by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfModeVCtxMem at hm; fperm hm, ?_⟩
  refine lkSfMkExpectedCsTypeSpec_total_safe hCw hCs hProg hIn
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hRIn)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F)
    (by fperm hm) fun expTy st1 ex1 m1 hp1 hle1 hExp1 hm1 => ?_
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hp1On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp1
  have hEnv1 := sfSafeEnvInv_preserve hEnv
    (hp1On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h) hwf1
  have hMv1 := sfSafeMvTcInv_preserve hMvTc
    (hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h)
  have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp1.2)
    (by fperm hm1)
  have hm1Up := sep_mono (fun _ => tcMem_mono_gl (d := mvTc) (stRaw := blk) (rt := rt)
    (pool := 0#64) (envRaw := mvEnv) hp1.2) (by fperm h1)
  have hBag1 :
      bagAdd (bagOfOptPtr expTy) (bagAdd ex1 (bagAdd envData.bag (bagAdd mvTc.bag roots))) =
      bagAdd (bagOfOptPtr expTy) (bagAdd envData.bag (bagAdd mvTc.bag (bagAdd ex1 roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag1] at hm1Up
  have hPrf1 : LiveExprIn st1.1 pf proofExpr :=
    liveExprIn_mono_on hle1 (fun _ _ hp hs => TwoZoneReach.step hp hs)
      (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hRPrf) hPrf
  have hRPrf1 : HeapReach st1.1 (fun q => 0 < bagAdd envData.bag (bagAdd ex1 roots) q) pf :=
    heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega)
      (lkHeapLeOn_reach_mono (fun p o hp ho => hle1 p o
        (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho) hRPrf)
  have hp01R : LkDecodePreservesReach st st1 roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) fun _ _ => trivial,
     fun p o hp ho => hle1 p o
       (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho⟩
  refine sfProofGatePostExp_total_safe core hDeqPost hEqSafe (proofOff := 40#64) (mrd := mrd)
    (fl := fl) hrtNe hEnv1 hMv1 hPrf1 hRPrf1 hExp1
    (F := lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
      lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F)
    (fun mx hmx =>
      ⟨by unfold lkSfWpTriggerMem at hmx; exact ⟨_, by fperm hmx⟩,
       by unfold lkSfModeVCtxMem at hmx; exact ⟨_, by fperm hmx⟩,
       by unfold lkSfModeVCtxMem at hmx; exact ⟨_, by fperm hmx⟩⟩)
    (by fperm hm1Up) fun prfOk werr' st' ex' mvTc' mvEnv' m' hp1' hEnv' hMv' hWerr hm' => ?_
  have hp0' : LkDecodePreservesReach st st' roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hp01R.trans (hp1'.mono (fun _ hq => bagAdd_pos_right hq) fun q hq => by
      rcases hq with rfl | rfl | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr fun _ hmF =>
          sep_mem_of_left (by fperm hmF : (F ⋆ (lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
            lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12)) _) hF))
  have hPn' := liveNatIn_mono_on hp0'.2 hRPn hProg
  have hIn' := liveNatIn_mono_on hp0'.2 hRIn hIn
  have hbf : bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag (bagAdd ex1 roots))) =
      bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbf] at hm'
  have hm'Sep : (lkDecodeModel.inv rt st'
      (bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F)) m' := by
    fperm hm'
  exact hQ prfOk werr' st' (bagAdd ex' ex1) mvTc' mvEnv' m' hp0' hEnv' hMv'
    (fun hok => ⟨hWerr hok, ⟨liveNatIn_ne_zero_pg hm'Sep hPn', hPn'⟩,
      ⟨liveNatIn_ne_zero_pg hm'Sep hIn', hIn'⟩⟩) (by fperm hm')

/-- **Total Memory-Safe Termination of `lk_sf_nb_check_proof` (`werr0 := 0#32`)**
matching `SF-E5-ModeVSafe` Round-3 `SfNativeBinCheckProofSafe`! -/
theorem lkSfNbCheckProofSpec_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx cbCtx envP blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {idx : Nat} {shW : List (BitVec 64)} (hidx : idx < shW.length)
    {b0N b1N b0Sz b1Sz wc proofE t7 : BitVec 64}
    {shE sbaE zbaE proofExpr : LkExpr} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envP envData)
    (hMvTc : sfSafeMvTcInv st blk mvEnv mvTc)
    (hSh : shW[idx]'hidx ≠ 0#64 → LiveExprIn st.1 (shW[idx]'hidx) shE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) (shW[idx]'hidx))
    (hSba : LiveExprIn st.1 sbaH sbaE)
    (hRSba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) sbaH)
    (hZba : LiveExprIn st.1 zbaH zbaE)
    (hRZba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) zbaH)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
           array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
           array64 singH shW ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envP envData → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧
        lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
       array64 singH shW ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkSfNbCheckProofSpec
      (lkSfNbMkExpectedTypeSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
        (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
          lkExprMkAppReachSpec)
        lkIncSpec lkDecReachSpec lkExprMkAppReachSpec)
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
      core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec
      (rt, wctx, cbCtx, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfNbCheckProofSpec, lkCps]
  refine ⟨envP, trBuf, _,
    by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem at hm; fperm hm, ?_⟩
  refine lkSfNbMkExpectedTypeSpec_total_safe hidx hSh hSba hRSba hZba hRZba hB0 hB1
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hRB1)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F)
    (by fperm hm) fun expTy st1 ex1 m1 hp1 hle1 hExp1 hm1 => ?_
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hp1On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp1
  have hEnv1 := sfSafeEnvInv_preserve hEnv
    (hp1On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h) hwf1
  have hMv1 := sfSafeMvTcInv_preserve hMvTc
    (hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h)
  have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp1.2)
    (by fperm hm1)
  have hm1Up := sep_mono (fun _ => tcMem_mono_gl (d := mvTc) (stRaw := blk) (rt := rt)
    (pool := 0#64) (envRaw := mvEnv) hp1.2) (by fperm h1)
  have hBag1 :
      bagAdd (bagOfOptPtr expTy) (bagAdd ex1 (bagAdd envData.bag (bagAdd mvTc.bag roots))) =
      bagAdd (bagOfOptPtr expTy) (bagAdd envData.bag (bagAdd mvTc.bag (bagAdd ex1 roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag1] at hm1Up
  have hPrf1 : LiveExprIn st1.1 proofE proofExpr :=
    liveExprIn_mono_on hle1 (fun _ _ hp hs => TwoZoneReach.step hp hs)
      (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hRPrf) hPrf
  have hRPrf1 : HeapReach st1.1 (fun q => 0 < bagAdd envData.bag (bagAdd ex1 roots) q) proofE :=
    heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega)
      (lkHeapLeOn_reach_mono (fun p o hp ho => hle1 p o
        (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho) hRPrf)
  have hp01R : LkDecodePreservesReach st st1 roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) fun _ _ => trivial,
     fun p o hp ho => hle1 p o
       (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho⟩
  refine sfProofGatePostExp_total_safe core hDeqPost hEqSafe (proofOff := 48#64) (mrd := mrd)
    (fl := fl) hrtNe hEnv1 hMv1 hPrf1 hRPrf1 hExp1
    (F := lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
      array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
      array64 singH shW ⋆ F)
    (fun mx hmx =>
      ⟨by
        simp only [array64, BitVec.add_assoc] at hmx
        rw [show (8 : BitVec 64) + 8 = 16#64 by decide,
          show (8 : BitVec 64) + 16#64 = 24#64 by decide,
          show (8 : BitVec 64) + 24#64 = 32#64 by decide,
          show (8 : BitVec 64) + 32#64 = 40#64 by decide,
          show (8 : BitVec 64) + 40#64 = 48#64 by decide] at hmx
        exact ⟨_, by fperm hmx⟩,
       by unfold lkSfNativeBinCtxMem at hmx; exact ⟨_, by fperm hmx⟩,
       by unfold lkSfNativeBinCtxMem at hmx; exact ⟨_, by fperm hmx⟩⟩)
    (by fperm hm1Up) fun prfOk werr' st' ex' mvTc' mvEnv' m' hp1' hEnv' hMv' hWerr hm' => ?_
  have hp0' : LkDecodePreservesReach st st' roots
      (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hp01R.trans (hp1'.mono (fun _ hq => bagAdd_pos_right hq) fun q hq => by
      rcases hq with rfl | rfl | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr fun _ hmF =>
          sep_mem_of_left (by fperm hmF : (F ⋆
            (lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
             array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
             array64 singH shW)) _) hF))
  have hB0' := liveNatIn_mono_on hp0'.2 hRB0 hB0
  have hB1' := liveNatIn_mono_on hp0'.2 hRB1 hB1
  have hbf : bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag (bagAdd ex1 roots))) =
      bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbf] at hm'
  have hm'Sep : (lkDecodeModel.inv rt st'
      (bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
       array64 singH shW ⋆ F)) m' := by
    fperm hm'
  exact hQ prfOk werr' st' (bagAdd ex' ex1) mvTc' mvEnv' m' hp0' hEnv' hMv'
    (fun hok => ⟨hWerr hok, ⟨liveNatIn_ne_zero_pg hm'Sep hB0', hB0'⟩,
      ⟨liveNatIn_ne_zero_pg hm'Sep hB1', hB1'⟩⟩) (by fperm hm')

/-- **Direct Compiled `Func.wpRoInd` Theorem for `lk_sf_mode_v_check_proof.body`** (`werr0 := 0#32`)
over ANY `Γ` binding all 11 callees! -/
theorem lk_sf_mode_v_check_proof_compiled_total_safe (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {modeV : Bool} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqM : ScSpecMono S_eq)
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hMkExp : Γ.Has "lk_sf_mk_expected_cs_type"
      (lkSfMkExpectedCsTypeSpec
        (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
          lkNatFromU64ReachSpec lkExprMkAppReachSpec)
        lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec))
    (hFp : Γ.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hSync : Γ.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec))
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTcInit : Γ.Has "lk_tc_init" lkTcInitSpec)
    (hTcDest : Γ.Has "lk_tc_destroy" lkTcDestroyExtSpec)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" core.S_tcCheck)
    (hDeq : Γ.Has "lk_tc_is_def_eq" core.S_tcIsDefEq)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    {wctx envP blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {k32 p32 : BitVec 32} {pN iN sL fu pf : BitVec 64} {mctx : BitVec 64}
    {cwE csE proofExpr : LkExpr} {progNat inBufNat : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envP envData)
    (hMvTc : sfSafeMvTcInv st blk mvEnv mvTc)
    (hCw : cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cw)
    (hCs : cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cs)
    (hProg : LiveNatIn st.1 pN progNat) (hIn : LiveNatIn st.1 iN inBufNat)
    (hPrf : LiveExprIn st.1 pf proofExpr)
    (hRPn : HeapReach st.1 (fun q => 0 < roots q) pN)
    (hRIn : HeapReach st.1 (fun q => 0 < roots q) iN)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) pf)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
           lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envP envData → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' pN (.nat progNat) ∧
        lkDecodeModel.den st' iN (.nat inBufNat)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m' →
      Q (prfOk, ()) m') :
    Func.wpRoInd ro Γ Ψ lk_sf_mode_v_check_proof.body (rt, wctx, mctx, ()) m Q X := by
  have hMkExpM : SpecMono (lkSfMkExpectedCsTypeSpec
      (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
        lkNatFromU64ReachSpec lkExprMkAppReachSpec)
      lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec) := by
    have hApp3M : SpecMono (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
        lkNatFromU64ReachSpec lkExprMkAppReachSpec) := by
      rintro ⟨rt0, hd0, tr0, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨pN, R0, hm0, h1⟩ hi
      refine ⟨pN, R0, hm0, lkCps_mono lkIncSpec_mono h1 fun () m1 ⟨pN1, R1, hm1, h2⟩ =>
        ⟨pN1, R1, hm1, lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h2 fun ⟨eP, ⟨⟩⟩ m2 h3 => ?_⟩⟩
      dsimp only at h3 ⊢
      by_cases hep : eP = 0#64; · rw [ite_eq_left hep] at h3 ⊢; exact hi _ _ h3
      rw [ite_eq_right hep] at h3 ⊢; rcases h3 with ⟨iN, R2, hm2, h4⟩
      refine ⟨iN, R2, hm2, lkCps_mono lkIncSpec_mono h4 fun () m3 ⟨iN1, R3, hm3, h5⟩ =>
        ⟨iN1, R3, hm3, lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h5 fun ⟨eI, ⟨⟩⟩ m4 h6 => ?_⟩⟩
      dsimp only at h6 ⊢
      by_cases hei : eI = 0#64
      · rw [ite_eq_left hei] at h6 ⊢; exact lkCps_mono lkDecReachSpec_mono h6 fun _ _ h => hi _ _ h
      rw [ite_eq_right hei] at h6 ⊢; rcases h6 with ⟨sL, R4, hm4, h7⟩
      refine ⟨sL, R4, hm4, lkCps_mono lkNatFromU64ReachSpec_mono h7 fun ⟨sN, ⟨⟩⟩ m5 h8 => ?_⟩
      dsimp only at h8 ⊢
      by_cases hsn : sN = 0#64
      · rw [ite_eq_left hsn] at h8 ⊢
        exact lkCps_mono lkDecReachSpec_mono h8 fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
      rw [ite_eq_right hsn] at h8 ⊢
      refine lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h8 fun ⟨eS, ⟨⟩⟩ m6 h9 => ?_
      dsimp only at h9 ⊢
      by_cases hes : eS = 0#64
      · rw [ite_eq_left hes] at h9 ⊢
        exact lkCps_mono lkDecReachSpec_mono h9 fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
      rw [ite_eq_right hes] at h9 ⊢
      refine lkCps_mono lkIncSpec_mono h9 fun () m7 h10 =>
        lkCps_mono lkExprMkAppReachSpec_mono h10 fun ⟨a1, ⟨⟩⟩ m8 h11 => ?_
      dsimp only at h11 ⊢
      by_cases ha1 : a1 = 0#64
      · rw [ite_eq_left ha1] at h11 ⊢
        exact lkCps_mono lkDecReachSpec_mono h11 fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
            lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
      rw [ite_eq_right ha1] at h11 ⊢
      refine lkCps_mono lkExprMkAppReachSpec_mono h11 fun ⟨a2, ⟨⟩⟩ m9 h12 => ?_
      dsimp only at h12 ⊢
      by_cases ha2 : a2 = 0#64
      · rw [ite_eq_left ha2] at h12 ⊢
        exact lkCps_mono lkDecReachSpec_mono h12 fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
            lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
      rw [ite_eq_right ha2] at h12 ⊢
      exact lkCps_mono lkExprMkAppReachSpec_mono h12 fun ⟨a3, ⟨⟩⟩ m10 h13 =>
        lkCps_mono lkDecReachSpec_mono h13 fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
            lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
    rintro ⟨rt0, mc0, tr0, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨k0, cw0, cs0, R0, hm0, hbr⟩ hi
    refine ⟨k0, cw0, cs0, R0, hm0, ?_⟩
    dsimp only at hbr ⊢
    by_cases hhd : (if k0 = 2#32 then cw0 else cs0) = 0#64
    · rw [ite_eq_left hhd] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right hhd] at hbr ⊢
    refine lkCps_mono hApp3M hbr fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases ha3 : a3 = 0#64; · rw [ite_eq_left ha3] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right ha3] at h1 ⊢
    by_cases hk3 : k0 = 3#32; · rw [ite_eq_left hk3] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hk3] at h1 ⊢; rcases h1 with ⟨f0, R1, hm1, h2⟩
    refine ⟨f0, R1, hm1, lkCps_mono lkNatFromU64ReachSpec_mono h2 fun ⟨fN, ⟨⟩⟩ m2 h3 => ?_⟩
    dsimp only at h3 ⊢
    by_cases hfn : fN = 0#64
    · rw [ite_eq_left hfn] at h3 ⊢; exact lkCps_mono lkDecReachSpec_mono h3 fun _ _ h => hi _ _ h
    rw [ite_eq_right hfn] at h3 ⊢
    refine lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h3 fun ⟨eF, ⟨⟩⟩ m3 h4 => ?_
    dsimp only at h4 ⊢
    by_cases hef : eF = 0#64
    · rw [ite_eq_left hef] at h4 ⊢; exact lkCps_mono lkDecReachSpec_mono h4 fun _ _ h => hi _ _ h
    rw [ite_eq_right hef] at h4 ⊢
    exact lkCps_mono lkExprMkAppReachSpec_mono h4 fun ⟨a4, ⟨⟩⟩ m4 h5 =>
      lkCps_mono lkDecReachSpec_mono h5 fun _ _ h => hi _ _ h
  exact lk_sf_mode_v_check_proof_wp ro Γ Ψ hMkExpM (lkEnvConstProofFastpathSpec_mono_pg hEqM)
    (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesExtSpec_mono)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨pl, R, hm, hk⟩ hi =>
      ⟨pl, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩)
    lkTcDestroyExtSpec_mono core.hChkM core.hDeqM lkDecReachSpec_mono
    hMkExp hFp hSync hMal hFree hTcInit hTcDest hNil hChk hDeq hDec
    (rt, wctx, mctx, ()) m Q X
    (lkSfModeVCheckProofSpec_total_safe core hDeqPost hEqSafe hrtNe hEnv hMvTc hCw hCs hProg hIn
      hPrf hRPn hRIn hRPrf hm hQ)

/-- **Direct Compiled `Func.wpRoInd` Theorem for `lk_sf_nb_check_proof.body`** (`werr0 := 0#32`)
over ANY `Γ` binding all 11 callees! -/
theorem lk_sf_nb_check_proof_compiled_total_safe (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {modeV : Bool} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqM : ScSpecMono S_eq)
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hMkExp : Γ.Has "lk_sf_nb_mk_expected_type"
      (lkSfNbMkExpectedTypeSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
        (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
          lkExprMkAppReachSpec)
        lkIncSpec lkDecReachSpec lkExprMkAppReachSpec))
    (hFp : Γ.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hSync : Γ.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec))
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTcInit : Γ.Has "lk_tc_init" lkTcInitSpec)
    (hTcDest : Γ.Has "lk_tc_destroy" lkTcDestroyExtSpec)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" core.S_tcCheck)
    (hDeq : Γ.Has "lk_tc_is_def_eq" core.S_tcIsDefEq)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    {wctx cbCtx envP blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {idx : Nat} {shW : List (BitVec 64)} (hidx : idx < shW.length)
    {b0N b1N b0Sz b1Sz wc proofE t7 : BitVec 64}
    {shE sbaE zbaE proofExpr : LkExpr} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envP envData)
    (hMvTc : sfSafeMvTcInv st blk mvEnv mvTc)
    (hSh : shW[idx]'hidx ≠ 0#64 → LiveExprIn st.1 (shW[idx]'hidx) shE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) (shW[idx]'hidx))
    (hSba : LiveExprIn st.1 sbaH sbaE)
    (hRSba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) sbaH)
    (hZba : LiveExprIn st.1 zbaH zbaE)
    (hRZba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) zbaH)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
           array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
           array64 singH shW ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envP envData → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧
        lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
       array64 singH shW ⋆ F) m' →
      Q (prfOk, ()) m') :
    Func.wpRoInd ro Γ Ψ lk_sf_nb_check_proof.body (rt, wctx, cbCtx, ()) m Q X := by
  have hMkExpM : SpecMono (lkSfNbMkExpectedTypeSpec
      (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
      (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
        lkExprMkAppReachSpec)
      lkIncSpec lkDecReachSpec lkExprMkAppReachSpec) := by
    have hBnM : SpecMono (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec
        lkExprMkAppReachSpec) := by
      rintro ⟨rt0, hd0, n0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
      refine lkCps_mono lkIncSpec_mono h fun () m1 h1 =>
        lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h1 fun ⟨lit, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hl0 : lit = 0#64; · rw [ite_eq_left hl0] at h2 ⊢; exact hi _ _ h2
      rw [ite_eq_right hl0] at h2 ⊢
      exact lkCps_mono lkIncSpec_mono h2 fun () m3 h3 =>
        lkCps_mono lkExprMkAppReachSpec_mono h3 fun _ _ h => hi _ _ h
    have hU6M : SpecMono (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec
        lkIncSpec lkExprMkAppReachSpec) := by
      rintro ⟨rt0, hd0, rc0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
      refine lkCps_mono lkNatFromU64ReachSpec_mono h fun ⟨rn, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hrn : rn = 0#64; · rw [ite_eq_left hrn] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right hrn] at h1 ⊢
      refine lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h1 fun ⟨rl, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hrl : rl = 0#64; · rw [ite_eq_left hrl] at h2 ⊢; exact hi _ _ h2
      rw [ite_eq_right hrl] at h2 ⊢
      exact lkCps_mono lkIncSpec_mono h2 fun () m3 h3 =>
        lkCps_mono lkExprMkAppReachSpec_mono h3 fun _ _ h => hi _ _ h
    rintro ⟨rt0, nc0, tr0, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨sHds, i0, sH, R0, hm0, hbr⟩ hi
    refine ⟨sHds, i0, sH, R0, hm0, ?_⟩
    by_cases hsh : sH = 0#64; · rw [ite_eq_left hsh] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right hsh] at hbr ⊢; rcases hbr with ⟨sb, b0, R1, hm1, h1⟩
    refine ⟨sb, b0, R1, hm1, lkCps_mono hBnM h1 fun ⟨e0, ⟨⟩⟩ m1 h2 => ?_⟩
    dsimp only at h2 ⊢
    by_cases he0 : e0 = 0#64; · rw [ite_eq_left he0] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right he0] at h2 ⊢; rcases h2 with ⟨sb1, b1, R2, hm2, h3⟩
    refine ⟨sb1, b1, R2, hm2, lkCps_mono hBnM h3 fun ⟨e1, ⟨⟩⟩ m2 h4 => ?_⟩
    dsimp only at h4 ⊢
    by_cases he1 : e1 = 0#64
    · rw [ite_eq_left he1] at h4 ⊢; exact lkCps_mono lkDecReachSpec_mono h4 fun _ _ h => hi _ _ h
    rw [ite_eq_right he1] at h4 ⊢; rcases h4 with ⟨zb, w0, R3, hm3, h5⟩
    refine ⟨zb, w0, R3, hm3, lkCps_mono hU6M h5 fun ⟨e2, ⟨⟩⟩ m3 h6 => ?_⟩
    dsimp only at h6 ⊢
    by_cases he2 : e2 = 0#64
    · rw [ite_eq_left he2] at h6 ⊢
      exact lkCps_mono lkDecReachSpec_mono h6 fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
    rw [ite_eq_right he2] at h6 ⊢
    refine lkCps_mono lkIncSpec_mono h6 fun () m4 h7 =>
      lkCps_mono lkExprMkAppReachSpec_mono h7 fun ⟨a1, ⟨⟩⟩ m5 h8 => ?_
    dsimp only at h8 ⊢
    by_cases ha1 : a1 = 0#64
    · rw [ite_eq_left ha1] at h8 ⊢
      exact lkCps_mono lkDecReachSpec_mono h8 fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
    rw [ite_eq_right ha1] at h8 ⊢
    refine lkCps_mono lkExprMkAppReachSpec_mono h8 fun ⟨a2, ⟨⟩⟩ m6 h9 => ?_
    dsimp only at h9 ⊢
    by_cases ha2 : a2 = 0#64
    · rw [ite_eq_left ha2] at h9 ⊢
      exact lkCps_mono lkDecReachSpec_mono h9 fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
    rw [ite_eq_right ha2] at h9 ⊢
    exact lkCps_mono lkExprMkAppReachSpec_mono h9 fun ⟨a3, ⟨⟩⟩ m7 h10 =>
      lkCps_mono lkDecReachSpec_mono h10 fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
          lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
  exact lk_sf_nb_check_proof_wp ro Γ Ψ hMkExpM (lkEnvConstProofFastpathSpec_mono_pg hEqM)
    (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesExtSpec_mono)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨pl, R, hm, hk⟩ hi =>
      ⟨pl, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩)
    lkTcDestroyExtSpec_mono core.hChkM core.hDeqM lkDecReachSpec_mono
    hMkExp hFp hSync hMal hFree hTcInit hTcDest hNil hChk hDeq hDec
    (rt, wctx, cbCtx, ()) m Q X
    (lkSfNbCheckProofSpec_total_safe core hDeqPost hEqSafe hidx hrtNe hEnv hMvTc hSh hSba hRSba
      hZba hRZba hB0 hB1 hPrf hRB0 hRB1 hRPrf hm hQ)

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 SfDeqAfterChkSafe
#assert_std3 sfProofGatePostExp_total_safe
#assert_std3 lkSfModeVCheckProofSpec_total_safe
#assert_std3 lkSfNbCheckProofSpec_total_safe
#assert_std3 lk_sf_mode_v_check_proof_compiled_total_safe
#assert_std3 lk_sf_nb_check_proof_compiled_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueProofGate
