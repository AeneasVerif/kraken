/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `0`-Hypothesis Finite-`Mem 64` Non-Vacuity Witnesses
(`SingleFile/UnivAddIndTotalSafeWitness`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Track `hSafe-A2` Deliverable 3:

1. **Case 1 (Zero-Mock Deterministic OOM `rc = 15#32`)**: real compiled
   `lk_sf_ad_add_inductive.body` on `mOom` (`regs = []`) proves deterministic `rc = 15#32`, storing
   `15#32` to `witErr` and preserving `lkDecodeModel.inv` + `LkTwoZoneExtInv` + `MultiHeapInv`.
2. **Case 2 (Zero-Mock Rejected Malformed Decl — Real Compiled 4-Function Chain)**: on concrete
   `mInd` with live boxed non-induct `pBadObj` (`hdr.tag = 3#8 ≠ 6#8`), proves BOTH deterministic
   non-OOM `rc = 2#32` (`rc ≠ 0#32 ∧ rc ≠ 15#32 ∧ m' = mInd`) on real compiled
   `lk_env_add_inductive.body` AND clean `rc ≠ 0#32` (`13#32 ∨ 15#32`) rejection on real compiled
   `lk_sf_ad_add_inductive.body` with real `lkTcStateDestroyExtSpec` + 3× `c0MheapFreeSpec`.
3. **Case 3 (Unit-Harness `witPopCacheAddIndSpec`: Valid Phase-1 `False : Prop` WITH Populated
   `c0` Cache `st = 1#32` + Shared `ngPfx` `rc ≥ 2`)**: drives real compiled
   `lk_sf_ad_add_inductive.body` → `lk_sf_ad_add_inductive_run.body` with unit-harness
   `witPopCacheAddIndSpec` (real `c0MheapMallocSpec` + `3× lkIncSpec`), allocating a real `24`-B
   `c0` cache buffer holding an occupied slot (`st = 1#32`) AND incrementing `ngPfx.rc` (`1 → 2`),
   tearing everything down cleanly via real freeing `lkTcStateDestroyExtSpec` +
   3× `c0MheapFreeSpec`.
4. **Case 4 (Real Compiled 4-Function Chain + 5 Inner Unit-Harness Stubs: Rejected Nested Phase-1
   `allowNested := false`)**: runs real compiled `lk_sf_ad_add_inductive.body` → `..._run.body` →
   `lk_env_add_inductive.body` → `lean__env_add_inductive.body` with real `lkIsScalarSpec` /
   `lkObjTagSpec` / `lkFieldGetSpec` / `lkDecObjSpec lkDecodeModel` + 5 inner unit-harness stubs
   in `witRejNestedCalleeEnv` forcing `nnested = 1 ≠ 0`, rejecting cleanly (`rc ≠ 0#32`) with real
   freeing `lkTcStateDestroyExtSpec` + `c0MheapFreeSpec` cleanup.
5. **Case 5 (Zero-Mock Non-OOM `SfOwnedTcStateExtData` Init→Destroy + Direct
   `sfDeclStepTotalSafe_induct_only` with Unit-Harness `witPopCacheAddIndSpec`)**:
   - **5a (Zero-Mock):** runs `lkTcStateInitExt_twoZoneExt_owned` →
     `lkTcStateDestroyExt_twoZoneExt_owned` on concrete non-OOM `mInd` (`¬ MultiMayOom regs8 46 ∧
     ¬ MultiMayOom regs8 32`) AND executes `lkTcStateDestroyExt_twoZoneExt_owned` UNCONDITIONALLY
     on concrete post-`ok = 1#32` `mPost` (`wit_post_tcInit_mem_exists`)!
   - **5b (Unit-Harness `witPopCacheAddIndSpec`):** invokes `sfDeclStepTotalSafe_induct_only`
     directly on concrete `mInd` + `witFalseIndDecl` (`False : Prop`)!
6. **`0`-Hypothesis Master Theorem (`nv_addIndTotalSafe_zero_hyp`):**
   verified at compile time via `#eval` (`info.type.isForall == false`) and `#assert_std3`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ExprMap
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.Inductive Env.InductiveNested Env.InductiveNestedWp
open Env.InductiveNestedWp2 Env.InductiveNestedWp4
open TypeChecker.State TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeCb UnivAddIndTotalSafeCore
open UnivAddIndTotalSafeWrap UnivAddIndTotalSafeWitnessBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndTotalSafeWitness leaked arch imports: {arch.toList}"

private theorem wit_case1_oom_compiled :
    ∃ (mOom : Mem 64) (Rsl : Mem 64 → Prop),
      let Γ := witAddIndEnv (fun _ _ _ _ => False)
      let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
      (lkDecodeModel.inv witRt st0 bagEmpty ⋆
       LkDecodeEnvData.empty.mem st0 witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mOom ∧
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, 0#64, witErr, ()) mOom
        (fun (rc, ()) m' =>
          rc = 15#32 ∧
          (lkDecodeModel.inv witRt st0 bagEmpty ⋆
           LkDecodeEnvData.empty.mem st0 witEnv ⋆
           lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
           region witSt 216 ⋆ cell (t := i32) witErr 15#32 ⋆ Rsl) m' ∧
          (LkTwoZoneExtInv witRt st0.1 LkPersistMap.empty st0.2 ⋆
           LkDecodeEnvData.empty.mem st0 witEnv ⋆
           lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
           region witSt 216 ⋆ cell (t := i32) witErr 15#32 ⋆ Rsl) m' ∧
          (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False) := by
  obtain ⟨mOom, Rsl, hmOom⟩ := wit_oom_mem_exists
  let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
  have hInv0 : (lkDecodeModel.inv witRt st0 bagEmpty ⋆
      LkDecodeEnvData.empty.mem st0 witEnv ⋆
      lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
      region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mOom := by
    have t := sep_mono (P := MultiHeapInv witRt [] AllocMap.empty ⋆
      lkRtMetaMem witRt { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
                        , liveMpzLimbs := 0, oomDrops := 0 })
      (fun _ h => lkDecodeInv_of_empty_w h) (by fperm hmOom)
    fperm t
  refine ⟨mOom, Rsl, hInv0, ?_⟩
  have ⟨hMal, hFr, hStI, _, _, _, hRun⟩ := witAddIndEnv_has_all (S_addInd := fun _ _ _ _ => False)
  refine lk_sf_ad_add_inductive_wp witRo (witAddIndEnv (fun _ _ _ _ => False))
    (fun _ _ _ _ _ _ _ => False) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono
    (lkSfAdAddInductiveRunSpec_mono_wit lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2
      (fun _ _ _ _ _ _ h _ => False.elim h))
    hMal hFr hStI hRun (witCtx, witRt, 0#64, witEnv, 0#64, witErr, ()) mOom _ _ ?_
  dsimp only [lkSfAdAddInductiveSpec, lkCps]
  rw [ite_eq_right (by decide : ¬(witCtx = 0#64 ∨ witRt = 0#64 ∨ witEnv = 0#64))]
  -- Step `c0MheapMallocSpec` directly on `MultiHeapInv witRt [] AllocMap.empty` (non-OOM false)!
  refine ⟨[], AllocMap.empty, _, by fperm hmOom, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, _, _, _, _, _, _, _, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    dsimp only [sfWriteOptU32]; rw [ite_eq_right (by decide : witErr ≠ 0#64)]
    refine ⟨0#32, _, by fperm hm1, fun m2 hm2 => ?_⟩
    have hInv2 : (lkDecodeModel.inv witRt st0 bagEmpty ⋆
        (LkDecodeEnvData.empty.mem st0 witEnv ⋆
         lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         region witSt 216 ⋆ cell (t := i32) witErr 15#32 ⋆ Rsl)) m2 :=
      sep_mono (P := MultiHeapInv witRt [] AllocMap.empty ⋆
        lkRtMetaMem witRt { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
                          , liveMpzLimbs := 0, oomDrops := 0 })
        (fun _ h => lkDecodeInv_of_empty_w h) (by fperm hm2)
    exact ⟨rfl, by fperm hInv2, by have hTz := lkDecodeInv_to_twoZoneExt hInv2; fperm hTz,
      lkDecodeInv_to_multiHeapInv hInv2⟩
  · -- Impossible on `regs = []`: `SameRegionsGeom [] regs'` forces `regs' = []`, so `live` = ∅!
    exfalso
    have hNil : regs' = [] := List.eq_nil_of_length_eq_zero hgeom.1
    subst hNil
    obtain ⟨_, _, _, _, ⟨_, _, _, hml, _⟩, _⟩ := sep_iff.mp (by fperm hm1 :
      (MultiHeapInv witRt [] (AllocMap.empty.insert p cap) ⋆
       (region p cap ⋆ lkRtMetaMem witRt
         { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
         , liveMpzLimbs := 0, oomDrops := 0 } ⋆
        LkDecodeEnvData.empty.mem (LkHeapMap.empty, AllocMap.empty) witEnv ⋆
        lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
        region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl)) m1)
    have hEq := congrFun hml p
    simp [multiLive, AllocMap.insert, AllocMap.empty] at hEq

/-- **Case 2 (Zero-Mock Rejected Malformed Decl — Real Compiled 4-Function Chain)**:
on concrete `mInd` with live boxed non-induct `pBadObj` (`hdr.tag = 3#8 ≠ 6#8`), proves BOTH:
- deterministic non-OOM `rc = 2#32` (`rc ≠ 0#32 ∧ rc ≠ 15#32 ∧ m' = mInd`) on real compiled
  `lk_env_add_inductive.body` → `lean__env_add_inductive.body` (zero mocks!), AND
- clean rejection (`rc ≠ 0#32`, `13#32 ∨ 15#32`) on real compiled `lk_sf_ad_add_inductive.body` →
  `lk_sf_ad_add_inductive_run.body` → `lk_env_add_inductive.body` → `lean__env_add_inductive.body`
  with real freeing `lkTcStateDestroyExtSpec` + 3× `c0MheapFreeSpec`! -/
private theorem wit_case2_rejected_malformed_compiled :
    ∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let S_addInd := lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec witRejMalformedCalleeEnv)
      let Γ := witAddIndEnv S_addInd
      (∃ eo, stInd.1 pBadObj = some eo ∧ eo.hdr.tag = 3#8) ∧
      (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
       LkDecodeEnvData.empty.mem stInd witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mInd ∧
      -- Real compiled `lk_env_add_inductive.body` & `lean__env_add_inductive.body` soundness!
      (∀ xs mx Qx Xx, lkLeanEnvAddInductiveSpec witRejMalformedCalleeEnv xs mx Qx Xx →
        Func.wpRoInd witRo (witNestedCoreEnv witRejMalformedCalleeEnv)
          (fun _ _ _ _ _ _ _ => False) lean__env_add_inductive.body xs mx Qx Xx) ∧
      (∀ xs mx Qx Xx, S_addInd xs mx Qx Xx →
        Func.wpRoInd witRo (witNestedCoreEnv witRejMalformedCalleeEnv)
          (fun _ _ _ _ _ _ _ => False) lk_env_add_inductive.body xs mx Qx Xx) ∧
      (∀ xs mx Qx Xx,
        lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd
          xs mx Qx Xx →
        Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False)
          lk_sf_ad_add_inductive_run.body xs mx Qx Xx) ∧
      -- Deterministic non-OOM `rc = 2#32` (`rc ≠ 0#32 ∧ rc ≠ 15#32`) on `lk_env_add_inductive`!
      Func.wpRoInd witRo (witNestedCoreEnv witRejMalformedCalleeEnv)
        (fun _ _ _ _ _ _ _ => False) lk_env_add_inductive.body
        (witRt, 0#64, witEnv, pBadObj, witCtx, ()) mInd
        (fun (rc, ()) m' => rc = 2#32 ∧ rc ≠ 0#32 ∧ rc ≠ 15#32 ∧ m' = mInd)
        (fun _ _ _ _ => False) ∧
      -- Real compiled `lk_sf_ad_add_inductive.body` rejects `pBadObj` cleanly (`rc ≠ 0#32`)!
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, pBadObj, witErr, ()) mInd
        (fun (rc, ()) m' =>
          rc ≠ 0#32 ∧ (rc = 13#32 ∨ rc = 15#32) ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData),
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False) := by
  obtain ⟨mInd, stInd, pDecl, pBadObj, Rsl, _, _, _, hB0, hBns, _, hDenBad, ⟨eoBad, hHbad, hTag3⟩,
    _, _, hmInd⟩ := wit_ind_mem_exists
  let S_addInd := lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec witRejMalformedCalleeEnv)
  let Γ := witAddIndEnv S_addInd
  have hNoCore2 : ∀ xs m Q X, ¬ witRejMalformedCalleeEnv "lean__add_inductive_core" t6 tExpV
      xs m Q X := fun _ _ _ _ h => by simp [witRejMalformedCalleeEnv] at h
  have ⟨hLeanWp, hEnvAddWp⟩ := wit_nested_env_sound witRejMalformedCalleeEnv
    (fun _ _ _ _ h => by simp [witRejMalformedCalleeEnv] at h) hNoCore2
  have hAiM : SpecMono S_addInd := lkEnvAddInductiveSpec_mono_w _ hNoCore2
  have hDetEnvAdd : Func.wpRoInd witRo (witNestedCoreEnv witRejMalformedCalleeEnv)
      (fun _ _ _ _ _ _ _ => False) lk_env_add_inductive.body
      (witRt, 0#64, witEnv, pBadObj, witCtx, ()) mInd
      (fun (rc, ()) m' => rc = 2#32 ∧ rc ≠ 0#32 ∧ rc ≠ 15#32 ∧ m' = mInd)
      (fun _ _ _ _ => False) := by
    refine hEnvAddWp _ mInd _ _ ?_
    dsimp only [S_addInd, lkEnvAddInductiveSpec, lkLeanEnvAddInductiveSpec,
      Env.QuotProofs.lkCps, lkCps]
    rw [ite_eq_right (by decide : witRt ≠ 0#64)]
    rw [ite_eq_right (fun h => h.elim (by decide) (fun h2 => h2.elim (by decide) hB0))]
    refine ⟨_, (by
      simp [witRejMalformedCalleeEnv]; dsimp only [lkIsScalarSpec]
      exact ⟨by rw [hBns]; rfl, rfl⟩ :
      witRejMalformedCalleeEnv "lk_is_scalar" t1 [i32] (pBadObj, ()) mInd
        (fun r m' => r = (0#32, ()) ∧ m' = mInd) (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨isSc, ⟨⟩⟩ m1 ⟨hScEq, hmEq⟩; subst m1; dsimp only
    injection hScEq with hSc1; subst hSc1
    rw [ite_eq_right (by decide : ¬(0#32 : BitVec 32) ≠ 0#32)]
    obtain ⟨Rh0, hHdr⟩ := lkDecodeInv_obj_sep (rt := witRt) (p := pBadObj) (by fperm hmInd) hHbad
    obtain ⟨Rh, hmHdr⟩ : ∃ Rh, (LeanObjHdr.bytesRep.atPtr pBadObj eoBad.hdr ⋆ Rh) mInd := by
      unfold LkHeapObj.atPtr at hHdr
      exact ⟨LkObjPayload.atPtr pBadObj eoBad.cap eoBad.pay ⋆ Rh0, by fperm hHdr⟩
    refine ⟨_, (by
      simp [witRejMalformedCalleeEnv]; dsimp only [lkObjTagSpec]
      rw [ite_eq_right (by rw [hBns]; decide)]
      exact ⟨eoBad.hdr, Rh, hmHdr, rfl, rfl⟩ :
      witRejMalformedCalleeEnv "lk_decl_kind" t1 [i32] (pBadObj, ()) mInd
        (fun r m' => r = (eoBad.hdr.tag.setWidth 32, ()) ∧ m' = mInd)
        (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨dk, ⟨⟩⟩ m2 ⟨hDkEq, hmEq2⟩; subst m2; dsimp only
    injection hDkEq with hDk1; subst hDk1
    have hDk3 : eoBad.hdr.tag.setWidth 32 = 3#32 := by rw [hTag3]; decide
    rw [hDk3, ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 6#32)]
    exact ⟨rfl, by decide, by decide, rfl⟩
  refine ⟨mInd, stInd, pDecl, pBadObj, Rsl, ⟨eoBad, hHbad, hTag3⟩, hmInd, hLeanWp, hEnvAddWp,
    wit_run_sound hAiM, hDetEnvAdd, ?_⟩
  have ⟨hMal, hFr, hStI, _, _, _, hRun⟩ := witAddIndEnv_has_all (S_addInd := S_addInd)
  refine lk_sf_ad_add_inductive_wp witRo Γ (fun _ _ _ _ _ _ _ => False)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
    (lkSfAdAddInductiveRunSpec_mono_wit lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM)
    hMal hFr hStI hRun (witCtx, witRt, 0#64, witEnv, pBadObj, witErr, ()) mInd _ _ ?_
  have hmSlot : (lkDecodeModel.inv witRt stInd
        (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd bagEmpty (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
      LkDecodeEnvData.empty.mem stInd witEnv ⋆ sfPlainHookInv stInd bagEmpty ⋆
      lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
      sfOptErrSlot witErr ⋆ (region witSt 216 ⋆ Rsl)) mInd := by
    have hBE : bagAdd LkDecodeEnvData.empty.bag
        (bagAdd bagEmpty (bagAdd (bagSingle pBadObj) (bagSingle pDecl))) =
        bagAdd (bagSingle pBadObj) (bagSingle pDecl) := by
      funext q; simp [LkDecodeEnvData.empty, LkDecodeEnvData.bag, bagOfEnvSlots, bagAdd, bagEmpty]
    rw [hBE]
    have t1 : (sfOptErrSlot witErr ⋆
        (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
         LkDecodeEnvData.empty.mem stInd witEnv ⋆
         lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆ region witSt 216 ⋆ Rsl)) mInd := by
      unfold sfOptErrSlot; rw [ite_eq_right (by decide : witErr ≠ 0#64)]
      exact sep_mono (P := cell (t := i32) witErr 0#32)
        (P' := fun mx => ∃ old : BitVec 32, cell (t := i32) witErr old mx)
        (fun _ hc => ⟨0#32, hc⟩) (by fperm hmInd)
    have t2 : (sfPlainHookInv stInd bagEmpty ⋆
        (sfOptErrSlot witErr ⋆
         lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
         LkDecodeEnvData.empty.mem stInd witEnv ⋆
         lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆ region witSt 216 ⋆ Rsl)) mInd :=
      sep_mono (P := emp) (fun _ h => ⟨rfl, h⟩) (by rw [emp_sep]; fperm t1)
    fperm t2
  refine lkSfAdAddInductiveSpec_total_safe
    (EnvInv := fun _ _ _ => True) (IndTcInv := fun _ _ _ _ => True)
    (HookInv := sfPlainHookInv) (KeepRawHook := fun _ => False)
    (RcPost := fun irc => irc = 2#32)
    witRo_ind_match trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (sfPlainHookInv_local _) (fun _ _ _ _ _ h => False.elim h) ?_ hmSlot ?_
  · -- Execute `lkEnvAddInductiveSpec` on `pBadObj` (`witRejMalformedCalleeEnv`)!
    intro stRaw' ctxRaw' opsRaw' _ _ _ st4 ex4 indTc0 m4 K _ _ hEnvNe _ _ hOpsNe
      _ _ _ hp04 _ _ Fcall hm4 hK
    dsimp only [S_addInd, lkEnvAddInductiveSpec, lkLeanEnvAddInductiveSpec,
      Env.QuotProofs.lkCps, lkCps]
    rw [ite_eq_right (by decide : witRt ≠ 0#64)]
    rw [ite_eq_right (fun h => h.elim hEnvNe (fun h2 => h2.elim hOpsNe hB0))]
    -- `lk_is_scalar(pBadObj) = 0#32`
    refine ⟨_, (by
      simp [witRejMalformedCalleeEnv]; dsimp only [lkIsScalarSpec]
      exact ⟨by rw [hBns]; rfl, rfl⟩ :
      witRejMalformedCalleeEnv "lk_is_scalar" t1 [i32] (pBadObj, ()) m4
        (fun r m' => r = (0#32, ()) ∧ m' = m4) (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨isSc, ⟨⟩⟩ m4b ⟨hScEq, hmEq⟩
    subst m4b; dsimp only; injection hScEq with hSc1; subst hSc1
    rw [ite_eq_right (by decide : ¬(0#32 : BitVec 32) ≠ 0#32)]
    -- `lk_decl_kind(pBadObj)` reads `hdr.tag = 3#8 ≠ 6#8` via `lkDecodeInv_obj_sep`!
    have hDenBad4 : lkDecodeModel.denExpr st4 pBadObj (.sort .zero) :=
      hp04.1 pBadObj (.expr (.sort .zero)) (by simp [bagAdd, bagSingle]; omega) hDenBad
    obtain ⟨_, _, hCtor4, _, _⟩ := hDenBad4
    rcases hCtor4.2.2 with ⟨eo4, hHo4, hTag4, _, _⟩ | ⟨po, hP, _, _, _⟩
    · obtain ⟨Rh0, hHdr4⟩ := lkDecodeInv_obj_sep (rt := witRt) (p := pBadObj) (by fperm hm4) hHo4
      obtain ⟨Rh, hmHdr4⟩ : ∃ Rh, (LeanObjHdr.bytesRep.atPtr pBadObj eo4.hdr ⋆ Rh) m4 := by
        unfold LkHeapObj.atPtr at hHdr4
        exact ⟨LkObjPayload.atPtr pBadObj eo4.cap eo4.pay ⋆ Rh0, by fperm hHdr4⟩
      refine ⟨_, (by
        simp [witRejMalformedCalleeEnv]; dsimp only [lkObjTagSpec]
        rw [ite_eq_right (by rw [hBns]; decide)]
        exact ⟨eo4.hdr, Rh, hmHdr4, rfl, rfl⟩ :
        witRejMalformedCalleeEnv "lk_decl_kind" t1 [i32] (pBadObj, ()) m4
          (fun r m' => r = (eo4.hdr.tag.setWidth 32, ()) ∧ m' = m4) (fun _ _ _ _ => False)), ?_⟩
      rintro ⟨dk, ⟨⟩⟩ m4c ⟨hDkEq, hmEq2⟩
      subst m4c; dsimp only; injection hDkEq with hDk1; subst hDk1
      have hDkNe6 : eo4.hdr.tag.setWidth 32 ≠ 6#32 := fun heq => by
        have hlt := eo4.hdr.tag.isLt
        have htn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_setWidth, show (6#32 : BitVec 32).toNat = 6 from rfl] at htn
        omega
      rw [ite_eq_left hDkNe6]
      have hm4Back : (lkDecodeModel.inv witRt st4 (bagAdd bagEmpty (bagAdd LkDecodeEnvData.empty.bag
            (bagAdd indTc0.bag (bagAdd bagEmpty (bagAdd ex4 (bagAdd (bagSingle pBadObj)
              (bagSingle pDecl))))))) ⋆
          LkDecodeEnvData.empty.mem st4 witEnv ⋆ indTc0.mem st4 stRaw' witRt 0#64 witEnv ⋆
          lkSfCtxMem ctxRaw' stRaw' 0#64 100#64 100#64 0#32 0#32 ⋆
          sfPlainHookInv st4 bagEmpty ⋆ Fcall) m4 := by
        rw [bagAdd_empty_left]; exact hm4
      exact hK 2#32 st4 bagEmpty bagEmpty LkDecodeEnvData.empty indTc0 0#32 m4 rfl
        (LkDecodePreservesOn.refl _ _ _) trivial trivial hm4Back
    · cases hP
  · -- Postcondition: `fin = 13#32 ∨ fin = 15#32` (`≠ 0#32`!) + all invariants preserved!
    intro fin st' ex' hb' e' m' hFin _ _ hm' hTz hMh
    obtain ⟨_, _, _, _, ⟨hHbEq, _⟩, _⟩ := sep_iff.mp (by fperm hm' : (sfPlainHookInv st' hb' ⋆
      (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd e'.bag (bagAdd hb'
        (bagAdd (bagSingle pBadObj) (bagSingle pDecl))))) ⋆
       e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       sfOptErrVal witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    subst hHbEq
    have hRm := sep_mono (P := sfPlainHookInv st' bagEmpty) (P' := emp) (fun _ h => h.2)
      (by fperm hm' : (sfPlainHookInv st' bagEmpty ⋆
        (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd e'.bag (bagAdd bagEmpty
          (bagAdd (bagSingle pBadObj) (bagSingle pDecl))))) ⋆
         e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         sfOptErrVal witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    rw [emp_sep] at hRm
    have hFinCase : fin = 13#32 ∨ fin = 15#32 := by
      rcases hFin with ⟨hbad, _⟩ | rfl | ⟨irc, inE, rfl, rfl⟩
      · exact absurd hbad (by decide)
      · exact Or.inr rfl
      · unfold lkSfResolveIndErr lkSfIndErrToAdErr
        by_cases h15 : inE = 15#32 <;> simp [h15]
    have hNe0 : fin ≠ 0#32 := fun h0 => by rcases hFinCase with rfl | rfl <;> cases h0
    have hBagE : bagAdd ex' (bagAdd e'.bag (bagAdd bagEmpty
        (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) =
        bagAdd ex' (bagAdd e'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl))) := by
      funext q; simp [bagAdd, bagEmpty]
    rw [hBagE] at hRm
    unfold sfOptErrVal at hRm hTz; rw [ite_eq_right (by decide : witErr ≠ 0#64)] at hRm hTz
    have hTzR := sep_mono (P := sfPlainHookInv st' bagEmpty) (P' := emp) (fun _ h => h.2)
      (by fperm hTz : (sfPlainHookInv st' bagEmpty ⋆
        (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
         e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         cell (t := i32) witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    rw [emp_sep] at hTzR
    exact ⟨hNe0, hFinCase, st', ex', e', by fperm hRm, by fperm hTzR, hMh⟩


/-- **Case 3 (Unit-Harness `witPopCacheAddIndSpec`: Valid Phase-1 `False : Prop` WITH Populated
`c0` Cache `st = 1#32` + Shared `ngPfx` `rc ≥ 2`)**: runs real compiled
`lk_sf_ad_add_inductive.body` → `lk_sf_ad_add_inductive_run.body` with unit-harness
`witPopCacheAddIndSpec` (backed by real `c0MheapMallocSpec` + `3× lkIncSpec`) and tears down the
populated cache and shared `ngPfx` cleanly via real freeing `lkTcStateDestroyExtSpec` +
3× `c0MheapFreeSpec`! -/
private theorem wit_case3_valid_popcache_shared_ngpfx_compiled :
    ∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let S_addInd := witPopCacheAddIndSpec pBadObj
      let Γ := witAddIndEnv S_addInd
      lkDecodeModel.denDecl stInd pDecl witFalseIndDecl ∧
      (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
       LkDecodeEnvData.empty.mem stInd witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mInd ∧
      (∀ xs mx Qx Xx,
        lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd
          xs mx Qx Xx →
        Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False)
          lk_sf_ad_add_inductive_run.body xs mx Qx Xx) ∧
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, pDecl, witErr, ()) mInd
        (fun (rc, ()) m' =>
          (rc = 0#32 ∨ rc = 15#32) ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData),
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False) := by
  obtain ⟨mInd, stInd, pDecl, pBadObj, Rsl, _, _, _, _, _, hDenDecl, _, _, _, _, hmInd⟩ :=
    wit_ind_mem_exists
  let S_addInd := witPopCacheAddIndSpec pBadObj
  let Γ := witAddIndEnv S_addInd
  have hAiM : SpecMono S_addInd := witPopCacheAddIndSpec_mono pBadObj
  refine ⟨mInd, stInd, pDecl, pBadObj, Rsl, hDenDecl, hmInd, wit_run_sound hAiM, ?_⟩
  have ⟨hMal, hFr, hStI, _, _, _, hRun⟩ := witAddIndEnv_has_all (S_addInd := S_addInd)
  refine lk_sf_ad_add_inductive_wp witRo Γ (fun _ _ _ _ _ _ _ => False)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
    (lkSfAdAddInductiveRunSpec_mono_wit lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM)
    hMal hFr hStI hRun (witCtx, witRt, 0#64, witEnv, pDecl, witErr, ()) mInd _ _ ?_
  have hmSlot : (lkDecodeModel.inv witRt stInd
        (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd bagEmpty (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
      LkDecodeEnvData.empty.mem stInd witEnv ⋆ sfPlainHookInv stInd bagEmpty ⋆
      lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
      sfOptErrSlot witErr ⋆ (region witSt 216 ⋆ Rsl)) mInd := by
    have hBE : bagAdd LkDecodeEnvData.empty.bag
        (bagAdd bagEmpty (bagAdd (bagSingle pBadObj) (bagSingle pDecl))) =
        bagAdd (bagSingle pBadObj) (bagSingle pDecl) := by
      funext q; simp [LkDecodeEnvData.empty, LkDecodeEnvData.bag, bagOfEnvSlots, bagAdd, bagEmpty]
    rw [hBE]
    have t1 : (sfOptErrSlot witErr ⋆
        (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
         LkDecodeEnvData.empty.mem stInd witEnv ⋆
         lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆ region witSt 216 ⋆ Rsl)) mInd := by
      unfold sfOptErrSlot; rw [ite_eq_right (by decide : witErr ≠ 0#64)]
      exact sep_mono (P := cell (t := i32) witErr 0#32)
        (P' := fun mx => ∃ old : BitVec 32, cell (t := i32) witErr old mx)
        (fun _ hc => ⟨0#32, hc⟩) (by fperm hmInd)
    have t2 : (sfPlainHookInv stInd bagEmpty ⋆
        (sfOptErrSlot witErr ⋆
         lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
         LkDecodeEnvData.empty.mem stInd witEnv ⋆
         lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆ region witSt 216 ⋆ Rsl)) mInd :=
      sep_mono (P := emp) (fun _ h => ⟨rfl, h⟩) (by rw [emp_sep]; fperm t1)
    fperm t2
  refine lkSfAdAddInductiveSpec_total_safe
    (EnvInv := fun _ _ _ => True) (IndTcInv := fun _ _ _ _ => True)
    (HookInv := sfPlainHookInv) (KeepRawHook := fun _ => False)
    (RcPost := fun irc => irc = 0#32 ∨ irc = 1#32)
    witRo_ind_match trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (sfPlainHookInv_local _) (fun _ _ _ _ _ h => False.elim h) ?_ hmSlot ?_
  · intro stRaw' ctxRaw' opsRaw' tokS' tokC' tokO' st4 ex4 indTc0 m4 K _ _ _ _ _ _ _ _ _ _ _ _
      Fcall hm4 hK
    exact witPopCacheAddIndSpec_step_w (by simp [bagAdd, bagSingle]; omega)
      (fun mx hmx => by
        dsimp only [Fcall] at hmx; unfold lkSfIndTcOpsMem at hmx
        exact ⟨cell64 opsRaw' 0x400100#64 ⋆ cell64 (opsRaw' + 8#64) 0x400200#64 ⋆
          cell64 (opsRaw' + 16#64) 0x400300#64 ⋆ cell64 (opsRaw' + 24#64) 0x400400#64 ⋆
          cell64 (opsRaw' + 32#64) 0x400500#64 ⋆ cell64 (opsRaw' + 40#64) 0x400600#64 ⋆
          lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
          lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆ sfOptErrSlot witErr ⋆
          (region witSt 216 ⋆ Rsl), by fperm hmx⟩)
      hm4 fun irc st5 ex5 indTc' m5 hRc hp45 hm5 =>
        hK irc st5 ex5 bagEmpty LkDecodeEnvData.empty indTc' 0#32 m5 hRc hp45 trivial trivial hm5
  · intro fin st' ex' hb' e' m' hFin _ _ hm' hTz hMh
    obtain ⟨_, _, _, _, ⟨hHbEq, _⟩, _⟩ := sep_iff.mp (by fperm hm' : (sfPlainHookInv st' hb' ⋆
      (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd e'.bag (bagAdd hb'
        (bagAdd (bagSingle pBadObj) (bagSingle pDecl))))) ⋆
       e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       sfOptErrVal witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    subst hHbEq
    have hRm := sep_mono (P := sfPlainHookInv st' bagEmpty) (P' := emp) (fun _ h => h.2)
      (by fperm hm' : (sfPlainHookInv st' bagEmpty ⋆
        (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd e'.bag (bagAdd bagEmpty
          (bagAdd (bagSingle pBadObj) (bagSingle pDecl))))) ⋆
         e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         sfOptErrVal witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    rw [emp_sep] at hRm
    have hFinCase : fin = 0#32 ∨ fin = 15#32 := by
      rcases hFin with ⟨hbad, _⟩ | rfl | ⟨irc, inE, hRc, rfl⟩
      · exact absurd hbad (by decide)
      · exact Or.inr rfl
      · rcases hRc with rfl | rfl
        · left; simp [lkSfResolveIndErr, lkSfIndErrToAdErr]
        · right; unfold lkSfResolveIndErr lkSfIndErrToAdErr
          by_cases h15 : inE = 15#32 <;> simp [h15]
    have hBagE : bagAdd ex' (bagAdd e'.bag (bagAdd bagEmpty
        (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) =
        bagAdd ex' (bagAdd e'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl))) := by
      funext q; simp [bagAdd, bagEmpty]
    rw [hBagE] at hRm
    unfold sfOptErrVal at hRm hTz; rw [ite_eq_right (by decide : witErr ≠ 0#64)] at hRm hTz
    have hTzR := sep_mono (P := sfPlainHookInv st' bagEmpty) (P' := emp) (fun _ h => h.2)
      (by fperm hTz : (sfPlainHookInv st' bagEmpty ⋆
        (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
         e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         cell (t := i32) witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    rw [emp_sep] at hTzR
    exact ⟨hFinCase, st', ex', e', by fperm hRm, by fperm hTzR, hMh⟩

/-- **Case 4 (Rejected Nested Phase-1 `allowNested := false` — Real Compiled 4-Function Chain +
5 Inner Unit-Harness Stubs in `witRejNestedCalleeEnv`)**: runs real compiled
`lk_sf_ad_add_inductive.body` → `lk_sf_ad_add_inductive_run.body` → `lk_env_add_inductive.body` →
`lean__env_add_inductive.body` on concrete `mInd` + decoded `witFalseIndDecl` with real
`lkIsScalarSpec` / `lkObjTagSpec` / `lkFieldGetSpec` / `lkDecObjSpec lkDecodeModel` + 5 inner
unit-harness stubs (`lean__precheck_decl`, `lk_nested_state_new`,
`lean__elim_nested_inductive_fn__run`, `lk_env_clone_for_nested`, `lk_nested_state_destroy`)
forcing `nnested = 1#64 ≠ 0#64` Phase-1 rejection, calling real `lkDecObjSpec lkDecodeModel` +
`c0MheapFreeSpec` + `lkTcStateDestroyExtSpec` and returning `rc ≠ 0#32`! -/
private theorem wit_case4_rejected_nested_phase1_compiled :
    ∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let S_addInd :=
        lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec (witRejNestedCalleeEnv pDecl))
      let Γ := witAddIndEnv S_addInd
      lkDecodeModel.denDecl stInd pDecl witFalseIndDecl ∧
      (∀ xs mx Qx Xx, lkLeanEnvAddInductiveSpec (witRejNestedCalleeEnv pDecl) xs mx Qx Xx →
        Func.wpRoInd witRo (witNestedCoreEnv (witRejNestedCalleeEnv pDecl))
          (fun _ _ _ _ _ _ _ => False) lean__env_add_inductive.body xs mx Qx Xx) ∧
      (∀ xs mx Qx Xx, S_addInd xs mx Qx Xx →
        Func.wpRoInd witRo (witNestedCoreEnv (witRejNestedCalleeEnv pDecl))
          (fun _ _ _ _ _ _ _ => False) lk_env_add_inductive.body xs mx Qx Xx) ∧
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, pDecl, witErr, ()) mInd
        (fun (rc, ()) m' =>
          rc ≠ 0#32 ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData),
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False) := by
  obtain ⟨mInd, stInd, pDecl, pBadObj, Rsl, _, hD0, hDns, _, _, hDenDecl, _, _, _, _, hmInd⟩ :=
    wit_ind_mem_exists
  let Γc := witRejNestedCalleeEnv pDecl
  let S_addInd := lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)
  let Γ := witAddIndEnv S_addInd
  have hNoCore4 : ∀ xs m Q X, ¬ Γc "lean__add_inductive_core" t6 tExpV xs m Q X :=
    fun _ _ _ _ h => by simp [Γc, witRejNestedCalleeEnv] at h
  have ⟨hLeanWp, hEnvAddWp⟩ := wit_nested_env_sound Γc
    (fun _ _ _ _ h => by simp [Γc, witRejNestedCalleeEnv] at h) hNoCore4
  have hAiM : SpecMono S_addInd := lkEnvAddInductiveSpec_mono_w _ hNoCore4
  refine ⟨mInd, stInd, pDecl, pBadObj, Rsl, hDenDecl, hLeanWp, hEnvAddWp, ?_⟩
  have ⟨hMal, hFr, hStI, _, _, _, hRun⟩ := witAddIndEnv_has_all (S_addInd := S_addInd)
  refine lk_sf_ad_add_inductive_wp witRo Γ (fun _ _ _ _ _ _ _ => False)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
    (lkSfAdAddInductiveRunSpec_mono_wit lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM)
    hMal hFr hStI hRun (witCtx, witRt, 0#64, witEnv, pDecl, witErr, ()) mInd _ _ ?_
  have hmSlot : (lkDecodeModel.inv witRt stInd
        (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd bagEmpty (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
      LkDecodeEnvData.empty.mem stInd witEnv ⋆ sfPlainHookInv stInd bagEmpty ⋆
      lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
      sfOptErrSlot witErr ⋆ (region witSt 216 ⋆ Rsl)) mInd := by
    have hBE : bagAdd LkDecodeEnvData.empty.bag
        (bagAdd bagEmpty (bagAdd (bagSingle pBadObj) (bagSingle pDecl))) =
        bagAdd (bagSingle pBadObj) (bagSingle pDecl) := by
      funext q; simp [LkDecodeEnvData.empty, LkDecodeEnvData.bag, bagOfEnvSlots, bagAdd, bagEmpty]
    rw [hBE]
    have t1 : (sfOptErrSlot witErr ⋆
        (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
         LkDecodeEnvData.empty.mem stInd witEnv ⋆
         lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆ region witSt 216 ⋆ Rsl)) mInd := by
      unfold sfOptErrSlot; rw [ite_eq_right (by decide : witErr ≠ 0#64)]
      exact sep_mono (P := cell (t := i32) witErr 0#32)
        (P' := fun mx => ∃ old : BitVec 32, cell (t := i32) witErr old mx)
        (fun _ hc => ⟨0#32, hc⟩) (by fperm hmInd)
    have t2 : (sfPlainHookInv stInd bagEmpty ⋆
        (sfOptErrSlot witErr ⋆
         lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
         LkDecodeEnvData.empty.mem stInd witEnv ⋆
         lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆ region witSt 216 ⋆ Rsl)) mInd :=
      sep_mono (P := emp) (fun _ h => ⟨rfl, h⟩) (by rw [emp_sep]; fperm t1)
    fperm t2
  refine lkSfAdAddInductiveSpec_total_safe
    (EnvInv := fun _ _ _ => True) (IndTcInv := fun _ _ _ _ => True)
    (HookInv := sfPlainHookInv) (KeepRawHook := fun _ => False)
    (RcPost := fun irc => irc = 1#32)
    witRo_ind_match trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (sfPlainHookInv_local _) (fun _ _ _ _ _ h => False.elim h) ?_ hmSlot ?_
  · intro stRaw' ctxRaw' opsRaw' tokS' tokC' tokO' st4 ex4 indTc0 m4 K _ _ hEnvNe _ _ hOpsNe
      _ _ _ hp04 _ _ Fcall hm4 hK
    dsimp only [S_addInd, lkEnvAddInductiveSpec, lkLeanEnvAddInductiveSpec,
      Env.QuotProofs.lkCps, lkCps]
    rw [ite_eq_right (by decide : witRt ≠ 0#64)]
    rw [ite_eq_right (fun h => h.elim hEnvNe (fun h2 => h2.elim hOpsNe hD0))]
    refine ⟨_, (by
      simp [Γc, witRejNestedCalleeEnv]; dsimp only [lkIsScalarSpec]
      exact ⟨by rw [hDns]; rfl, rfl⟩ :
      Γc "lk_is_scalar" t1 [i32] (pDecl, ()) m4
        (fun r m' => r = (0#32, ()) ∧ m' = m4) (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨isSc, ⟨⟩⟩ m4b ⟨hScEq, hmEq1⟩; subst m4b; dsimp only
    injection hScEq with hSc1; subst hSc1
    rw [ite_eq_right (by decide : ¬(0#32 : BitVec 32) ≠ 0#32)]
    have hDenD4 : lkDecodeModel.denDecl st4 pDecl witFalseIndDecl :=
      hp04.1 pDecl (.decl witFalseIndDecl) (by simp [bagAdd, bagSingle]) hDenDecl
    obtain ⟨_, _, ⟨hdr4, Rh4, hmHdr4, hTag6⟩,
      ⟨_, npp4, _, _, hNppCell, _, _, _, _, hNppSc⟩⟩ :=
      lkDecodeInv_decl_induct_fields (by fperm hm4) hDenD4
    have hTag32 : hdr4.tag.setWidth 32 = 6#32 := by rw [hTag6]; decide
    refine ⟨_, (by
      simp [Γc, witRejNestedCalleeEnv]; dsimp only [lkObjTagSpec]
      rw [ite_eq_right (by rw [hDns]; decide)]
      exact ⟨hdr4, Rh4, hmHdr4, by rw [hTag32], rfl⟩ :
      Γc "lk_decl_kind" t1 [i32] (pDecl, ()) m4
        (fun r m' => r = (6#32, ()) ∧ m' = m4) (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨dk, ⟨⟩⟩ m4c ⟨hDkEq, hmEq2⟩; subst m4c; dsimp only; injection hDkEq with hDk1; subst hDk1
    rw [ite_eq_right (by decide : ¬(6#32 : BitVec 32) ≠ 6#32)]
    refine ⟨_, (by
      simp [Γc, witRejNestedCalleeEnv]; dsimp only [lkFieldGetSpec]
      obtain ⟨Rn, hmNp⟩ := hNppCell
      exact ⟨npp4, Rn, by simpa [show (8 + 1 * 8 : Nat) = 16 from rfl] using hmNp, rfl, rfl⟩ :
      Γc "lk_decl_induct_nparams" t1 [i64] (pDecl, ()) m4
        (fun r m' => r = (npp4, ()) ∧ m' = m4) (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨npv, ⟨⟩⟩ m4d ⟨hNpEq, hmEq3⟩; subst m4d; dsimp only; injection hNpEq with hNp1; subst npv
    have hNpScT : isTaggedScalar npp4 = true := by simpa using hNppSc
    refine ⟨_, (by
      simp [Γc, witRejNestedCalleeEnv]; dsimp only [lkIsScalarSpec]
      exact ⟨by rw [hNpScT]; rfl, rfl⟩ :
      Γc "lk_is_scalar" t1 [i32] (npp4, ()) m4
        (fun r m' => r = (1#32, ()) ∧ m' = m4) (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨npSc, ⟨⟩⟩ m4e ⟨hNpScEq, hmEq4⟩; subst m4e; dsimp only
    injection hNpScEq with hNpSc1; subst hNpSc1
    rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine ⟨_, (by simp [Γc, witRejNestedCalleeEnv] :
      Γc "lean__precheck_decl" t3 tExpV (witRt, 0#64, pDecl, ()) m4
        (fun r m' => r = (true, 0#32, ()) ∧ m' = m4) (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨okP, errP, ⟨⟩⟩ m4f ⟨hPEq, hmEq5⟩; subst m4f; dsimp only
    injection hPEq with hOk1 hPEq2; subst hOk1; injection hPEq2 with hErr1; subst hErr1
    simp only [Bool.true_eq_false, ↓reduceIte]
    let rts4 := bagAdd LkDecodeEnvData.empty.bag
      (bagAdd indTc0.bag (bagAdd bagEmpty (bagAdd ex4 (bagAdd (bagSingle pBadObj)
        (bagSingle pDecl)))))
    let F4 := LkDecodeEnvData.empty.mem st4 witEnv ⋆ indTc0.mem st4 stRaw' witRt 0#64 witEnv ⋆
      lkSfCtxMem ctxRaw' stRaw' 0#64 100#64 100#64 0#32 0#32 ⋆ sfPlainHookInv st4 bagEmpty ⋆ Fcall
    refine ⟨_, (by
      unfold Γc witRejNestedCalleeEnv
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact lkDecodeInv_mheap_malloc ⟨by decide, st4, rts4, F4, by dsimp only [rts4, F4]; fperm hm4,
        fun stO mO hpO hmO => Or.inl ⟨stO, rfl, hpO, hmO⟩,
        fun stN stA tokN mA hNe hp4A hLiveA hFreshA hmA =>
          Or.inr ⟨stA, tokN, hNe, hp4A, by simpa using hLiveA, hFreshA,
            by simpa using hmA⟩⟩ :
      Γc "lk_nested_state_new" t5 [i64]
        (witRt, 0#64, witEnv, pDecl, opsRaw', ()) m4
        (fun (stN, ()) mA =>
          (∃ stO, stN = 0#64 ∧ lkDecodeModel.PreservesRoots st4 stO rts4 ∧
            (lkDecodeModel.inv witRt stO rts4 ⋆ F4) mA) ∨
          (∃ stA tokN, stN ≠ 0#64 ∧ lkDecodeModel.PreservesRoots st4 stA rts4 ∧
            lkDecodeModel.rawLive stA stN 192 tokN ∧
            (∀ q szq tk, lkDecodeModel.rawLive st4 q szq tk → q ≠ stN) ∧
            (lkDecodeModel.inv witRt stA rts4 ⋆ region stN 192 ⋆
             lkDecodeModel.rawSlack stN 192 tokN ⋆ F4) mA))
        (fun _ _ _ _ => False)), ?_⟩
    rintro ⟨stN, ⟨⟩⟩ mA hRes
    rcases hRes with ⟨stO, rfl, hpO, hmO⟩ | ⟨stA, tokN, hStNNe, hp4A, hLiveN, hFreshN, hmA⟩
    · rw [ite_eq_left rfl]
      have hmO' : (lkDecodeModel.inv witRt stO (bagAdd bagEmpty rts4) ⋆
          LkDecodeEnvData.empty.mem stO witEnv ⋆ indTc0.mem stO stRaw' witRt 0#64 witEnv ⋆
          lkSfCtxMem ctxRaw' stRaw' 0#64 100#64 100#64 0#32 0#32 ⋆
          sfPlainHookInv stO bagEmpty ⋆ Fcall) mA := by
        rw [bagAdd_empty_left]; dsimp only [F4] at hmO
        have te := LkDecodeEnvData.empty.preserve (st' := stO) (fun _ _ _ hl => hpO.2 _ _ _ hl)
          (by fperm hmO : (LkDecodeEnvData.empty.mem st4 witEnv ⋆ _) mA)
        have tt := sep_mono (P := indTc0.mem st4 stRaw' witRt 0#64 witEnv)
          (fun _ h => lkDecodeTcStateData_preserve_on h (fun _ _ _ _ hl => hpO.2 _ _ _ hl))
          (by fperm te)
        fperm [sfPlainHookInv] tt
      exact hK 1#32 stO bagEmpty bagEmpty LkDecodeEnvData.empty indTc0 0#32 mA rfl
        (LkDecodePreservesOn.of_preservesRoots
          (hpO.mono fun _ hq => by dsimp only [rts4, bagAdd] at hq ⊢; omega))
        trivial trivial hmO'
    · rw [ite_eq_right hStNNe]
      have hs0 := wit_region_split (a := stN) (n₁ := 184) (n₂ := 8) (by decide) (m := mA)
        (by fperm hmA)
      obtain ⟨w1, hW1⟩ := sep_ex_l.mp (sep_mono (P := region (stN + 184#64) 8)
        (fun _ h => region_to_cell_bits (b := 8) h) (by fperm hs0))
      -- `lean__elim_nested_inductive_fn__run`: writes `nnested = 1` + real `lk_inc(pDecl)`!
      refine ⟨_, (by
        unfold Γc witRejNestedCalleeEnv
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        have hW1' : (cell (t := i64) (stN + 184#64) w1 ⋆
            (region stN 184 ⋆ lkDecodeModel.inv witRt stA rts4 ⋆
             lkDecodeModel.rawSlack stN 192 tokN ⋆ F4)) mA := by fperm hW1
        refine ⟨w1, _, hW1', fun mB hmB => ?_⟩
        have hDeclPos : 0 < rts4 pDecl := by dsimp only [rts4, bagAdd, bagSingle]; simp; omega
        exact lkDecodeInv_inc ⟨witRt, stA, rts4,
          cell64 (stN + 184#64) 1#64 ⋆ region stN 184 ⋆ lkDecodeModel.rawSlack stN 192 tokN ⋆ F4,
          hDeclPos, by fperm hmB, fun stB mC hpAB hmC =>
            ⟨rfl, stB, hpAB, by fperm hmC⟩⟩ :
        Γc "lean__elim_nested_inductive_fn__run" t2 tExpE (witRt, stN, ()) mA
          (fun r mC => r = (true, pDecl, 0#32, ()) ∧
            ∃ stB, lkDecodeModel.PreservesRoots stA stB rts4 ∧
              (lkDecodeModel.inv witRt stB (bagAdd (bagSingle pDecl) rts4) ⋆
               cell64 (stN + 184#64) 1#64 ⋆ region stN 184 ⋆
               lkDecodeModel.rawSlack stN 192 tokN ⋆ F4) mC)
          (fun _ _ _ _ => False)), ?_⟩
      rintro ⟨okR, decl', errR, ⟨⟩⟩ mC ⟨hREq, stB, hpAB, hmC⟩
      dsimp only
      injection hREq with hOkR hREq2; subst hOkR
      injection hREq2 with hDeclR hREq3; subst decl'
      injection hREq3 with hErrR; subst hErrR
      simp only [Bool.true_eq_false, ↓reduceIte]
      -- `mRd64 (stN + 184#64)` reads `nnested = 1#64 ≠ 0#64`!
      refine ⟨1#64, _, by fperm hmC, ?_⟩
      dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      -- `lk_env_clone_for_nested` returns `0#64` (Phase-1 nested rejection)!
      refine ⟨_, (by simp [Γc, witRejNestedCalleeEnv] :
        Γc "lk_env_clone_for_nested" t3 [i64] (witRt, 0#64, witEnv, ()) mC
          (fun r m' => r = (0#64, ()) ∧ m' = mC) (fun _ _ _ _ => False)), ?_⟩
      rintro ⟨auxEnv, ⟨⟩⟩ mC2 ⟨hAEq, hmEqC⟩; subst mC2; dsimp only
      injection hAEq with hAux1; subst hAux1
      rw [ite_eq_left rfl]
      -- `cDec Γc witRt pDecl` via REAL `lkDecObjSpec lkDecodeModel`!
      refine ⟨_, (by
        unfold Γc witRejNestedCalleeEnv
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        exact ⟨stB, rts4,
          cell64 (stN + 184#64) 1#64 ⋆ region stN 184 ⋆ lkDecodeModel.rawSlack stN 192 tokN ⋆ F4,
          by fperm hmC, fun _ stC exC mD hpBC hmD => ⟨stC, exC, hpBC, by fperm hmD⟩⟩ :
        Γc "lk_dec" t2 [i32] (witRt, pDecl, ()) mC
          (fun _ mD => ∃ stC exC, lkDecodeModel.PreservesRoots stB stC rts4 ∧
            (lkDecodeModel.inv witRt stC (bagAdd exC rts4) ⋆
             cell64 (stN + 184#64) 1#64 ⋆ region stN 184 ⋆
             lkDecodeModel.rawSlack stN 192 tokN ⋆ F4) mD)
          (fun _ _ _ _ => False)), ?_⟩
      rintro ⟨_, ⟨⟩⟩ mD ⟨stC, exC, hpBC, hmD⟩
      -- Merge `region stN 184 ⋆ cell64 (stN + 184) 1#64` back to `region stN 192` and free `stN`!
      have hReg192 : (lkDecodeModel.inv witRt stC (bagAdd exC rts4) ⋆
          region stN 192 ⋆ lkDecodeModel.rawSlack stN 192 tokN ⋆ F4) mD := by
        have t1 := sep_mono (P := cell64 (stN + 184#64) 1#64)
          (P' := region (stN + 184#64) 8)
          (fun _ hc => ⟨Int.toBytes 8 (1#64).toInt, by decide, hc.symm⟩)
          (by fperm hmD)
        have t2 := wit_region_merge (a := stN) (n₁ := 184) (n₂ := 8) (by decide) (by fperm t1)
        fperm t2
      have hLiveC : lkDecodeModel.rawLive stC stN 192 tokN :=
        hpBC.2 stN 192 tokN (hpAB.2 stN 192 tokN hLiveN)
      -- Tighten `F4` to `Eq mF4` so `LkDecodeEnvData.empty.mem` & `indTc0.mem` transfer cleanly!
      obtain ⟨mIS, mF4, huS, hdS, hIS, hF4⟩ := sep_iff.mp (by fperm hReg192 :
        ((lkDecodeModel.inv witRt stC (bagAdd exC rts4) ⋆
          region stN 192 ⋆ lkDecodeModel.rawSlack stN 192 tokN) ⋆ F4) mD)
      have hStNIn : stN ∈ mIS :=
        sep_mem_of_left (by fperm hIS :
          ((region stN 192 ⋆ lkDecodeModel.rawSlack stN 192 tokN) ⋆
           lkDecodeModel.inv witRt stC (bagAdd exC rts4)) mIS)
          (fun _ hr => lkDecodeRawLive_region_mem_base hLiveC hr)
      have hF4NeStN : ∀ q, q ∈ mF4 → q ≠ stN := fun q hq heq =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdS stN)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hStNIn, heq ▸ hq⟩)
      have hReg192Eq : (lkDecodeModel.inv witRt stC (bagAdd exC rts4) ⋆
          region stN 192 ⋆ lkDecodeModel.rawSlack stN 192 tokN ⋆ Eq mF4) mD := by
        have t := sep_iff.mpr ⟨mIS, mF4, huS, hdS, hIS, rfl⟩; fperm t
      refine ⟨_, (by
        unfold Γc witRejNestedCalleeEnv
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        exact lkDecodeInv_mheap_free ⟨stC, bagAdd exC rts4, 192, tokN, Eq mF4, hLiveC, hReg192Eq,
          fun stD mE hpCD hmE => ⟨stD, hpCD, hmE⟩⟩ :
        Γc "lk_nested_state_destroy" [i64, i32] [] (stN, 0#32, ()) mD
          (fun () mE => ∃ stD,
            lkDecodeModel.PreservesRootsExcept stC stD (bagAdd exC rts4) stN ∧
            (lkDecodeModel.inv witRt stD (bagAdd exC rts4) ⋆ Eq mF4) mE)
          (fun _ _ _ _ => False)), ?_⟩
      rintro ⟨⟩ mE ⟨stD, hpCD, hmE⟩
      have hp4D : LkDecodePreservesOn st4 stD (bagAdd ex4 (bagAdd (bagSingle pBadObj)
          (bagSingle pDecl)))
          (fun q => q = witEnv ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
            False ∨ ∀ mF, Fcall mF → q ∈ mF) :=
        lkDecodePreservesOn_malloc_free
          (hp4A.mono fun _ hq => by dsimp only [rts4, bagAdd] at hq ⊢; omega) hFreshN
          (LkDecodePreservesOn.of_preservesRoots
            ((hpAB.trans hpBC).mono fun _ hq => by dsimp only [rts4, bagAdd] at hq ⊢; omega))
          (hpCD.mono fun _ hq => by dsimp only [rts4, bagAdd] at hq ⊢; omega)
      have hF4D : (LkDecodeEnvData.empty.mem stD witEnv ⋆ indTc0.mem stD stRaw' witRt 0#64 witEnv ⋆
          lkSfCtxMem ctxRaw' stRaw' 0#64 100#64 100#64 0#32 0#32 ⋆
          sfPlainHookInv stD bagEmpty ⋆ Fcall) mF4 := by
        dsimp only [F4] at hF4
        obtain ⟨mE1, mR1, hu1, hd1, hE1, hR1⟩ := sep_iff.mp (by fperm hF4 :
          (LkDecodeEnvData.empty.mem st4 witEnv ⋆
           (indTc0.mem st4 stRaw' witRt 0#64 witEnv ⋆
            (lkSfCtxMem ctxRaw' stRaw' 0#64 100#64 100#64 0#32 0#32 ⋆
             sfPlainHookInv st4 bagEmpty ⋆ Fcall))) mF4)
        obtain ⟨mT1, mR2, hu2, hd2, hT1, hR2⟩ := sep_iff.mp hR1
        have hpAD_raw : ∀ q szq tk, q ∈ mF4 → lkDecodeModel.rawLive st4 q szq tk →
            lkDecodeModel.rawLive stD q szq tk := fun q szq tk hq hl =>
          hpCD.2 q szq tk (hF4NeStN q hq) (hpBC.2 q szq tk (hpAB.2 q szq tk (hp4A.2 q szq tk hl)))
        have hE1' := lkDecodeEnvData_preserve_on hE1 fun q szq tk hq hl =>
          hpAD_raw q szq tk (by rw [← hu1, union_eq, mem_union_iff]; exact Or.inl hq) hl
        have hT1' := lkDecodeTcStateData_preserve_on hT1 fun q szq tk hq hl =>
          hpAD_raw q szq tk (by
            rw [← hu1, ← hu2, union_eq, mem_union_iff]
            exact Or.inr (by rw [union_eq, mem_union_iff]; exact Or.inl hq)) hl
        have t := sep_iff.mpr
          ⟨mE1, mR1, hu1, hd1, hE1', sep_iff.mpr ⟨mT1, mR2, hu2, hd2, hT1', hR2⟩⟩
        fperm [sfPlainHookInv] t
      have hmE' := sep_mono_r (Q := Eq mF4) (fun _ h => h ▸ hF4D) hmE
      exact hK 1#32 stD exC bagEmpty LkDecodeEnvData.empty indTc0 0#32 mE rfl hp4D trivial trivial
        (by dsimp only [rts4] at hmE'; fperm hmE')
  · intro fin st' ex' hb' e' m' hFin _ _ hm' hTz hMh
    obtain ⟨_, _, _, _, ⟨hHbEq, _⟩, _⟩ := sep_iff.mp (by fperm hm' : (sfPlainHookInv st' hb' ⋆
      (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd e'.bag (bagAdd hb'
        (bagAdd (bagSingle pBadObj) (bagSingle pDecl))))) ⋆
       e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       sfOptErrVal witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    subst hHbEq
    have hRm := sep_mono (P := sfPlainHookInv st' bagEmpty) (P' := emp) (fun _ h => h.2)
      (by fperm hm' : (sfPlainHookInv st' bagEmpty ⋆
        (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd e'.bag (bagAdd bagEmpty
          (bagAdd (bagSingle pBadObj) (bagSingle pDecl))))) ⋆
         e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         sfOptErrVal witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    rw [emp_sep] at hRm
    have hNe0 : fin ≠ 0#32 := by
      rcases hFin with ⟨_, rfl⟩ | rfl | ⟨irc, inE, rfl, rfl⟩
      · decide
      · decide
      · exact lkSfResolveIndErr_ne_zero (by decide)
    have hBagE : bagAdd ex' (bagAdd e'.bag (bagAdd bagEmpty
        (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) =
        bagAdd ex' (bagAdd e'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl))) := by
      funext q; simp [bagAdd, bagEmpty]
    rw [hBagE] at hRm
    unfold sfOptErrVal at hRm hTz; rw [ite_eq_right (by decide : witErr ≠ 0#64)] at hRm hTz
    have hTzR := sep_mono (P := sfPlainHookInv st' bagEmpty) (P' := emp) (fun _ h => h.2)
      (by fperm hTz : (sfPlainHookInv st' bagEmpty ⋆
        (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
         e'.mem st' witEnv ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         cell (t := i32) witErr fin ⋆ (region witSt 216 ⋆ Rsl))) m')
    rw [emp_sep] at hTzR
    exact ⟨hNe0, st', ex', e', by fperm hRm, by fperm hTzR, hMh⟩

private theorem nodup_length_le_of_subset :
    ∀ (l s : List (BitVec 64)), l.Nodup → (∀ x ∈ l, x ∈ s) → l.length ≤ s.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l', s, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ s := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ l', x ∈ s.erase a := fun x hx =>
      (List.mem_erase_of_ne (by intro heq; subst heq; exact hnd.1 hx)).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset l' (s.erase a) hnd.2 hsub'
    have hlen : (s.erase a).length = s.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < s.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- **Case 5 (Zero-Mock Non-OOM `SfOwnedTcStateExtData` Init→Destroy + Direct
`sfDeclStepTotalSafe_induct_only` on Concrete `mInd` + `witFalseIndDecl`)**:
1. **5a (Zero-Mock):** runs `lkTcStateInitExt_twoZoneExt_owned` →
   `lkTcStateDestroyExt_twoZoneExt_owned` directly on concrete non-OOM `mInd`
   (`¬ MultiMayOom regs8 46 ∧ ¬ MultiMayOom regs8 32`, NOT `mOom`!), AND executes
   `lkTcStateDestroyExt_twoZoneExt_owned` UNCONDITIONALLY (zero `if ok = 0#32` branch!) on
   concrete post-`ok = 1#32` `mPost` (`wit_post_tcInit_mem_exists`)!
2. **5b (Unit-Harness `witPopCacheAddIndSpec`):** invokes `sfDeclStepTotalSafe_induct_only`
   directly on concrete `mInd` + `witFalseIndDecl` (`False : Prop`)! -/
private theorem wit_case5_twoZoneExt_and_declStep_induct :
    (∃ (mInd : Mem 64) (stInd : DecodeSt) (Rsl : Mem 64 → Prop)
        (regs8 : List RegionEntry) (live7 : AllocMap) (Rmh : Mem 64 → Prop),
      (MultiHeapInv witRt regs8 live7 ⋆ Rmh) mInd ∧
      ¬ MultiMayOom regs8 46 ∧ ¬ MultiMayOom regs8 32 ∧
      lkTcStateInitExtSpec (witSt, witRt, 0#64, witEnv, ()) mInd
        (fun (ok, ()) m1 =>
          if ok = 0#32 then
            (LkTwoZoneExtInv witRt stInd.1 LkPersistMap.empty stInd.2 ⋆
             region witSt 216 ⋆ lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
             Rsl) m1
          else
            lkTcStateDestroyExtSpec (witSt, ()) m1
              (fun () m2 =>
                ∃ H2 live2,
                  (LkTwoZoneExtInv witRt H2 LkPersistMap.empty live2 ⋆
                   region witSt 216 ⋆
                   lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ Rsl) m2)
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) ∧
    (∃ (mPost : Mem 64) (d : SfOwnedTcStateExtData LkHeapMap.empty) (RslP : Mem 64 → Prop),
      d.envVer = lkTcEnvVerTag witEnv 0#64 ∧
      (LkTwoZoneExtInv witRt d.heap LkPersistMap.empty AllocMap.empty ⋆
       d.structMem witSt witRt 0#64 witEnv ⋆
       lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ RslP) mPost ∧
      lkTcStateDestroyExtSpec (witSt, ()) mPost
        (fun () m2 =>
          ∃ H2, d.postDestroyHeap H2 ∧
            (LkTwoZoneExtInv witRt H2 LkPersistMap.empty AllocMap.empty ⋆
             region witSt 216 ⋆
             lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ RslP) m2)
        (fun _ _ _ _ => False)) ∧
    (∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let Ψ : CodeSpecEnv := fun fn as bs xs mx Qx Xx =>
        if h : fn = 0x400B00#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
          lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
            (lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec
              (witPopCacheAddIndSpec pBadObj))
            (h.2.1 ▸ xs) mx (h.2.2 ▸ Qx) Xx
        else False
      let S_decl := lkSfCheckDeclHooksSpec witRo c0MheapMallocSpec c0MheapFreeSpec
        (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False)))
      lkDecodeModel.denDecl stInd pDecl witFalseIndDecl ∧
      lkCps S_decl (witRt, 0#64, witSt, pDecl, 1#32, 0#64, ())
        (fun (_rc, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag)
            (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData),
            LkDecodePreservesOn stInd st' (bagSingle pDecl)
              (fun q => q = witEnv ∨ q = witSt ∨ False ∨
                ∀ mF, (cell (t := i32) witErr 0#32 ⋆ Rsl) mF → q ∈ mF) ∧
            (witEnv = witEnv ∧ envData' = LkDecodeEnvData.empty) ∧
            0 < tcData'.bag pBadObj ∧
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag
                  (bagAdd hBag' (bagSingle pDecl))))) ⋆
             envData'.mem st' witEnv ⋆ tcData'.mem st' witSt witRt 0#64 witEnv ⋆
             sfPlainHookInv st' hBag' ⋆ (cell (t := i32) witErr 0#32 ⋆ Rsl)) m') mInd) := by
  obtain ⟨mInd, stInd, pDecl, pBadObj, Rsl, hSt2E, _, _, _, _, hDenDecl, _, _,
    ⟨ks, hKsLen, hKs⟩, ⟨regs8, live7, Rmh, hmRegs8, hNoOom46, hNoOom32⟩, hmInd⟩ :=
    wit_ind_mem_exists
  refine ⟨?_, ?_, ?_⟩
  · -- Sub-witness 5a-i: direct `LkTwoZoneExtInv` init → destroy on concrete non-OOM `mInd`!
    have hTz0 := lkDecodeInv_to_twoZoneExt (by fperm hmInd)
    rw [hSt2E] at hTz0
    have hmTz : (LkTwoZoneExtInv witRt stInd.1 LkPersistMap.empty AllocMap.empty ⋆
        region witSt 216 ⋆
        lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
        (lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
         cell (t := i32) witErr 0#32 ⋆ Rsl)) mInd := by
      have hEnvUn : ∀ mx, LkDecodeEnvData.empty.mem stInd witEnv mx →
          lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 mx := fun _ h => by
        unfold LkDecodeEnvData.mem LkDecodeEnvData.empty at h
        rw [ite_eq_left rfl] at h; exact h.2.2
      have t := sep_mono (P := LkDecodeEnvData.empty.mem stInd witEnv) hEnvUn (by fperm hTz0)
      fperm t
    let EnvRest : Mem 64 → Prop :=
      cell64 witEnv 0#64 ⋆ cell64 (witEnv + 8#64) 0#64 ⋆ cell64 (witEnv + 16#64) 0#64 ⋆
      cell64 (witEnv + 24#64) 0#64 ⋆ cell (t := i32) (witEnv + 32#64) 256#32 ⋆
      cell (t := i32) (witEnv + 36#64) 0#32 ⋆ cell64 (witEnv + 48#64) 0#64 ⋆
      cell64 (witEnv + 56#64) 0#64
    let Ftz := EnvRest ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
      cell (t := i32) witErr 0#32 ⋆ Rsl
    have hmTzSplit : (LkTwoZoneExtInv witRt stInd.1 LkPersistMap.empty AllocMap.empty ⋆
        region witSt 216 ⋆ cell64 (witEnv + 40#64) 0#64 ⋆ Ftz) mInd := by
      unfold lkEnvFullMem lkEnvStructMem at hmTz; dsimp only [Ftz, EnvRest]; fperm hmTz
    have hNoWrapInd : ∀ w : Runtime.ProofsLeanObjDec.LkZoneCoreData witRt stInd.1 []
        LkHeapMap.empty 0 AllocMap.empty 0, w.rm.liveObjs + 2 < 2 ^ 64 := fun w => by
      have hSub : ∀ x ∈ w.addrs, x ∈ ks := fun x hx => by
        obtain ⟨o, ho⟩ := (w.domH x).mpr hx; exact hKs x o ho
      have hLenLe : w.addrs.length ≤ 7 :=
        hKsLen ▸ nodup_length_le_of_subset w.addrs ks w.nd hSub
      have hLo := w.liveObjs
      simp only [List.length_nil, Nat.add_zero] at hLo
      omega
    refine ⟨mInd, stInd, lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
      cell (t := i32) witErr 0#32 ⋆ Rsl, regs8, live7, Rmh, hmRegs8, hNoOom46, hNoOom32, ?_⟩
    refine lkTcStateInitExt_twoZoneExt_owned (rt := witRt) (stRaw := witSt) (pool := 0#64)
      (envPtr := witEnv) (ver0 := 0#64) (H := stInd.1) (ext := AllocMap.empty) (F := Ftz)
      (by decide) (fun _ _ h => nomatch h) hNoWrapInd hmTzSplit
      (fun m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl, hSt2E]; dsimp only [Ftz, EnvRest] at hm1
        unfold lkEnvFullMem lkEnvStructMem; fperm hm1)
      (fun d1 m1 _ hm1 => by
        dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        exact lkTcStateDestroyExt_twoZoneExt_owned (ext := AllocMap.empty)
          (F := cell64 (witEnv + 40#64) 0#64 ⋆ Ftz)
          (fun _ _ h => nomatch h) (by fperm hm1)
          fun H2 m2 _ _ hm2 => ⟨H2, AllocMap.empty, by
            dsimp only [Ftz, EnvRest] at hm2; unfold lkEnvFullMem lkEnvStructMem; fperm hm2⟩)
  · -- Sub-witness 5a-ii: UNCONDITIONAL `lkTcStateDestroyExt_twoZoneExt_owned` on concrete `mPost`!
    obtain ⟨mPost, d, RslP, hVer, hmPost⟩ := wit_post_tcInit_mem_exists
    refine ⟨mPost, d, RslP, hVer, hmPost, ?_⟩
    exact lkTcStateDestroyExt_twoZoneExt_owned (ext := AllocMap.empty)
      (F := lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ RslP)
      (fun _ _ h => nomatch h) (by fperm hmPost)
      fun H2 m2 hPost _ hm2 => ⟨H2, hPost, by fperm hm2⟩
  · -- Sub-witness 5b: direct `sfDeclStepTotalSafe_induct_only` on `witFalseIndDecl`!
    let tc0 : LkDecodeTcStateData := LkDecodeTcStateData.init pBadObj 0#64
    have hTc0Mem : ∃ mTc, tc0.mem stInd witSt witRt 0#64 witEnv mTc ∧ region witSt 216 mTc := by
      let vals : List (BitVec 64) := [witRt, 0#64, witEnv, pBadObj, 0#64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      let bs := bytes64 vals
      have hl : bs.length = 216 := by simp [bs, vals, bytes64_length]
      refine ⟨bs.At witSt, ?_, ⟨bs, hl, rfl⟩⟩
      have hArr := array64_bytes witSt vals (by simp [vals])
      refine LkDecodeTcStateData.init_mem stInd ?_
      unfold lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem
      dsimp only [vals] at hArr
      simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at hArr ⊢
      fperm [witSt] hArr
    obtain ⟨mTc, hTcM, hTcR⟩ := hTc0Mem
    obtain ⟨mIndTc, hmIndTc⟩ := region_replace_w (by fperm hmInd) mTc hTcM hTcR
    refine ⟨mIndTc, stInd, pDecl, pBadObj,
      Rsl ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32,
      hDenDecl, ?_⟩
    have hBagTc : bagAdd LkDecodeEnvData.empty.bag
        (bagAdd tc0.bag (bagAdd bagEmpty (bagSingle pDecl))) =
        bagAdd (bagSingle pBadObj) (bagSingle pDecl) := by
      funext q
      simp [tc0, LkDecodeTcStateData.init_bag, LkDecodeEnvData.empty, LkDecodeEnvData.bag,
        bagOfEnvSlots, bagAdd, bagEmpty]
    have hmHook : (lkDecodeModel.inv witRt stInd
          (bagAdd LkDecodeEnvData.empty.bag
            (bagAdd tc0.bag (bagAdd bagEmpty (bagSingle pDecl)))) ⋆
        LkDecodeEnvData.empty.mem stInd witEnv ⋆ tc0.mem stInd witSt witRt 0#64 witEnv ⋆
        sfPlainHookInv stInd bagEmpty ⋆
        (cell (t := i32) witErr 0#32 ⋆
         (Rsl ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32))) mIndTc := by
      rw [hBagTc]
      have t : (sfPlainHookInv stInd bagEmpty ⋆
          (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
           LkDecodeEnvData.empty.mem stInd witEnv ⋆ tc0.mem stInd witSt witRt 0#64 witEnv ⋆
           cell (t := i32) witErr 0#32 ⋆ Rsl ⋆
           lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32)) mIndTc :=
        sep_mono (P := emp) (fun _ h => ⟨rfl, h⟩) (by rw [emp_sep]; fperm hmIndTc)
      fperm t
    let Ψ : CodeSpecEnv := fun fn as bs xs mx Qx Xx =>
      if h : fn = 0x400B00#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
        lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          (lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec
            (witPopCacheAddIndSpec pBadObj))
          (h.2.1 ▸ xs) mx (h.2.2 ▸ Qx) Xx
      else False
    have hStep : SfDeclStepTotalSafe
        (lkSfCheckDeclHooksSpec witRo c0MheapMallocSpec c0MheapFreeSpec
          (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
            (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
            (fun _ _ _ _ => False))))
        (fun d => match d with | .inductDecl _ _ _ _ => True | _ => False)
        (fun _ envRaw eD => envRaw = witEnv ∧ eD = LkDecodeEnvData.empty)
        (fun _ _ _ tcData => 0 < tcData.bag pBadObj)
        bagEmpty witRt 0#64 sfPlainHookInv (fun _ => False) :=
      sfDeclStepTotalSafe_induct_only
        (IndTcInv := fun _ _ _ _ => True) (S_addInd := witPopCacheAddIndSpec pBadObj)
        witRo_ad_match witRo_ind_match
        (fun xs mx Qx Xx h => by simp only [Ψ]; exact h)
        (fun h _ _ _ => h) (fun _ {_ _ _ _ _} _ h _ => h) (fun _ _ _ _ _ _ => trivial)
        sfPlainHookInv_local (fun _ _ _ _ _ h => False.elim h)
        (fun envRaw stRaw declPtr ctxOuter opsOuter stRaw' ctxRaw' opsRaw'
            _lps _np _tys _isU tokS' tokC' tokO' _st st4 restRoots hBag ex4
            envData tcData indTc0 m4 K Fouter
            _ _ _ _ _ _ _ hTc _ _ _ _ _ _ _ hEnv _ hm4 hK => by
          rcases hEnv with ⟨rfl, rfl⟩
          obtain ⟨_, _, _, _, ⟨hHbEq, _⟩, _⟩ := sep_iff.mp (by fperm hm4 :
            (sfPlainHookInv st4 hBag ⋆ _) m4)
          subst hHbEq
          exact witPopCacheAddIndSpec_step_w (by dsimp only [bagAdd]; omega)
            (fun mx hmx => by
              unfold lkSfIndTcOpsMem at hmx
              exact ⟨cell64 opsRaw' 0x400100#64 ⋆ cell64 (opsRaw' + 8#64) 0x400200#64 ⋆
                cell64 (opsRaw' + 16#64) 0x400300#64 ⋆ cell64 (opsRaw' + 24#64) 0x400400#64 ⋆
                cell64 (opsRaw' + 32#64) 0x400500#64 ⋆ cell64 (opsRaw' + 40#64) 0x400600#64 ⋆
                lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
                lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
                lkSfCtxMem ctxOuter stRaw 0#64 0#64 0#64 0#32 0#32 ⋆
                sfOptErrSlot (opsOuter + 48#64) ⋆ Fouter, by fperm hmx⟩)
            hm4 fun irc st5 ex5 indTc' m5 _ hp45 hm5 =>
              hK irc st5 ex5 bagEmpty LkDecodeEnvData.empty indTc' 0#32 m5 hp45
                ⟨rfl, rfl⟩ trivial hm5)
    exact hStep witEnv witSt pDecl witFalseIndDecl stInd (bagSingle pDecl) bagEmpty
      LkDecodeEnvData.empty tc0
      (cell (t := i32) witErr 0#32 ⋆ (Rsl ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32))
      mIndTc (by decide) (by decide) (by decide) trivial trivial ⟨rfl, rfl⟩
      (by simp [tc0, LkDecodeTcStateData.init_bag, bagSingle])
      (fun _ h => by simp [bagEmpty] at h) hDenDecl (by simp [bagSingle]) hmHook

public section

/-! ## 5. `0`-Hypothesis Master Witness (`nv_addIndTotalSafe_zero_hyp`, `isForall = false`) -/

/-- **Master `0`-Hypothesis Concrete Finite-`Mem 64` Non-Vacuity Witness
(`nv_addIndTotalSafe_zero_hyp`)**:
proves concrete finite-`Mem 64` `.inductDecl` total-safety executions with **ZERO hypotheses
(`isForall = false`, compile-time `#eval`-checked!)**, using real `(c0MheapMallocSpec,
c0MheapFreeSpec, lkTcStateInitExtSpec, lkTcStateDestroyExtSpec, lkSfResolveIndErrSpec)`:
1. **Zero-Mock:** deterministic OOM (`rc = 15#32`) on `mOom` (`regs = []`) via real compiled
   `lk_sf_ad_add_inductive.body`;
2. **Zero-Mock:** rejected malformed non-induct decl (`pBadObj`, `hdr.tag = 3#8 ≠ 6#8`) on concrete
   `mInd`, proving BOTH deterministic non-OOM `rc = 2#32` (`rc ≠ 0#32 ∧ rc ≠ 15#32 ∧ m' = mInd`) on
   real compiled `lk_env_add_inductive.body` AND clean `rc ≠ 0#32` (`13#32 ∨ 15#32`) rejection on
   real compiled `lk_sf_ad_add_inductive.body` → `..._run.body` → `lk_env_add_inductive.body` →
   `lean__env_add_inductive.body`;
3. **Unit-Harness `witPopCacheAddIndSpec`:** valid Phase-1 `False : Prop` `.inductDecl` WITH real
   populated `c0` cache (`e.state = 1#32`) + shared `ngPfx` (`rc ≥ 2`, `rc = 0#32 ∨ rc = 15#32`)
   torn down by real freeing `lkTcStateDestroyExtSpec` on real compiled
   `lk_sf_ad_add_inductive.body`;
4. **Real Compiled 4-Function Chain + 5 Inner Unit-Harness Stubs (`witRejNestedCalleeEnv`):**
   rejected nested Phase-1 (`allowNested := false`) `.inductDecl` (`nnested = 1 ≠ 0`, `rc ≠ 0#32`);
5. **Zero-Mock Non-OOM `LkTwoZoneExtInv` Init→Destroy + Unconditional Destroy on Concrete `mPost` +
   Direct `sfDeclStepTotalSafe_induct_only` (Unit-Harness `witPopCacheAddIndSpec`)** on
   `False : Prop`! -/
theorem nv_addIndTotalSafe_zero_hyp :
    -- (1) Zero-Mock: deterministic OOM (`rc = 15#32`) on real compiled `lk_sf_ad_add_inductive`
    (∃ (mOom : Mem 64) (Rsl : Mem 64 → Prop),
      let Γ := witAddIndEnv (fun _ _ _ _ => False)
      let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
      (lkDecodeModel.inv witRt st0 bagEmpty ⋆ LkDecodeEnvData.empty.mem st0 witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mOom ∧
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, 0#64, witErr, ()) mOom
        (fun (rc, ()) m' =>
          rc = 15#32 ∧
          (lkDecodeModel.inv witRt st0 bagEmpty ⋆ LkDecodeEnvData.empty.mem st0 witEnv ⋆
           lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
           region witSt 216 ⋆ cell (t := i32) witErr 15#32 ⋆ Rsl) m' ∧
          (LkTwoZoneExtInv witRt st0.1 LkPersistMap.empty st0.2 ⋆
           LkDecodeEnvData.empty.mem st0 witEnv ⋆
           lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
           region witSt 216 ⋆ cell (t := i32) witErr 15#32 ⋆ Rsl) m' ∧
          (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False)) ∧
    -- (2) Zero-Mock: rejected malformed decl (`tag = 3#8`, non-OOM `rc = 2#32` + 4-fn wrapper)
    (∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let S_addInd := lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec witRejMalformedCalleeEnv)
      let Γ := witAddIndEnv S_addInd
      (∃ eo, stInd.1 pBadObj = some eo ∧ eo.hdr.tag = 3#8) ∧
      (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
       LkDecodeEnvData.empty.mem stInd witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mInd ∧
      Func.wpRoInd witRo (witNestedCoreEnv witRejMalformedCalleeEnv)
        (fun _ _ _ _ _ _ _ => False) lk_env_add_inductive.body
        (witRt, 0#64, witEnv, pBadObj, witCtx, ()) mInd
        (fun (rc, ()) m' => rc = 2#32 ∧ rc ≠ 0#32 ∧ rc ≠ 15#32 ∧ m' = mInd)
        (fun _ _ _ _ => False) ∧
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, pBadObj, witErr, ()) mInd
        (fun (rc, ()) m' =>
          rc ≠ 0#32 ∧ (rc = 13#32 ∨ rc = 15#32) ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData),
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False)) ∧
    -- (3) Unit-Harness `witPopCacheAddIndSpec`: valid `False : Prop` with populated `c0` + `ngPfx`
    (∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let S_addInd := witPopCacheAddIndSpec pBadObj
      let Γ := witAddIndEnv S_addInd
      lkDecodeModel.denDecl stInd pDecl witFalseIndDecl ∧
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, pDecl, witErr, ()) mInd
        (fun (rc, ()) m' =>
          (rc = 0#32 ∨ rc = 15#32) ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData),
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False)) ∧
    -- (4) Real Compiled 4-Fn Chain + 5 Inner Unit-Harness Stubs: rejected nested Phase-1
    (∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let S_addInd :=
        lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec (witRejNestedCalleeEnv pDecl))
      let Γ := witAddIndEnv S_addInd
      lkDecodeModel.denDecl stInd pDecl witFalseIndDecl ∧
      Func.wpRoInd witRo Γ (fun _ _ _ _ _ _ _ => False) lk_sf_ad_add_inductive.body
        (witCtx, witRt, 0#64, witEnv, pDecl, witErr, ()) mInd
        (fun (rc, ()) m' =>
          rc ≠ 0#32 ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData),
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd (bagSingle pBadObj) (bagSingle pDecl)))) ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (LkTwoZoneExtInv witRt st'.1 LkPersistMap.empty st'.2 ⋆
             envData'.mem st' witEnv ⋆
             lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
             cell (t := i32) witErr rc ⋆ region witSt 216 ⋆ Rsl) m' ∧
            (∃ regs' live' Rmh, (MultiHeapInv witRt regs' live' ⋆ Rmh) m'))
        (fun _ _ _ _ => False)) ∧
    -- (5a-i) Zero-Mock: `LkTwoZoneExtInv` init→destroy on non-OOM `mInd` (`¬ MultiMayOom`)
    (∃ (mInd : Mem 64) (stInd : DecodeSt) (Rsl : Mem 64 → Prop)
        (regs8 : List RegionEntry) (live7 : AllocMap) (Rmh : Mem 64 → Prop),
      (MultiHeapInv witRt regs8 live7 ⋆ Rmh) mInd ∧
      ¬ MultiMayOom regs8 46 ∧ ¬ MultiMayOom regs8 32 ∧
      lkTcStateInitExtSpec (witSt, witRt, 0#64, witEnv, ()) mInd
        (fun (ok, ()) m1 =>
          if ok = 0#32 then
            (LkTwoZoneExtInv witRt stInd.1 LkPersistMap.empty stInd.2 ⋆
             region witSt 216 ⋆ lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
             Rsl) m1
          else
            lkTcStateDestroyExtSpec (witSt, ()) m1
              (fun () m2 =>
                ∃ H2 live2,
                  (LkTwoZoneExtInv witRt H2 LkPersistMap.empty live2 ⋆
                   region witSt 216 ⋆
                   lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ Rsl) m2)
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) ∧
    -- (5a-ii) Zero-Mock: UNCONDITIONAL `lkTcStateDestroyExtSpec` on concrete post-`ok=1` `mPost`
    (∃ (mPost : Mem 64) (d : SfOwnedTcStateExtData LkHeapMap.empty) (RslP : Mem 64 → Prop),
      d.envVer = lkTcEnvVerTag witEnv 0#64 ∧
      (LkTwoZoneExtInv witRt d.heap LkPersistMap.empty AllocMap.empty ⋆
       d.structMem witSt witRt 0#64 witEnv ⋆
       lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ RslP) mPost ∧
      lkTcStateDestroyExtSpec (witSt, ()) mPost
        (fun () m2 =>
          ∃ H2, d.postDestroyHeap H2 ∧
            (LkTwoZoneExtInv witRt H2 LkPersistMap.empty AllocMap.empty ⋆
             region witSt 216 ⋆
             lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ RslP) m2)
        (fun _ _ _ _ => False)) ∧
    -- (5b) Unit-Harness `witPopCacheAddIndSpec`: direct `sfDeclStepTotalSafe_induct_only` step
    (∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      let Ψ : CodeSpecEnv := fun fn as bs xs mx Qx Xx =>
        if h : fn = 0x400B00#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
          lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
            (lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec
              (witPopCacheAddIndSpec pBadObj))
            (h.2.1 ▸ xs) mx (h.2.2 ▸ Qx) Xx
        else False
      let S_decl := lkSfCheckDeclHooksSpec witRo c0MheapMallocSpec c0MheapFreeSpec
        (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False)))
      lkDecodeModel.denDecl stInd pDecl witFalseIndDecl ∧
      lkCps S_decl (witRt, 0#64, witSt, pDecl, 1#32, 0#64, ())
        (fun (_rc, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag)
            (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData),
            LkDecodePreservesOn stInd st' (bagSingle pDecl)
              (fun q => q = witEnv ∨ q = witSt ∨ False ∨
                ∀ mF, (cell (t := i32) witErr 0#32 ⋆ Rsl) mF → q ∈ mF) ∧
            (witEnv = witEnv ∧ envData' = LkDecodeEnvData.empty) ∧
            0 < tcData'.bag pBadObj ∧
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag
                  (bagAdd hBag' (bagSingle pDecl))))) ⋆
             envData'.mem st' witEnv ⋆ tcData'.mem st' witSt witRt 0#64 witEnv ⋆
             sfPlainHookInv st' hBag' ⋆ (cell (t := i32) witErr 0#32 ⋆ Rsl)) m') mInd) := by
  obtain ⟨m2, st2, pD2, pB2, R2, hTag2, hm2, _, _, _, hDet2, h2⟩ :=
    wit_case2_rejected_malformed_compiled
  obtain ⟨m3, st3, pD3, pB3, R3, hDen3, _, _, h3⟩ := wit_case3_valid_popcache_shared_ngpfx_compiled
  obtain ⟨m4, st4, pD4, pB4, R4, hDen4, _, _, h4⟩ := wit_case4_rejected_nested_phase1_compiled
  obtain ⟨h5a, h5aPost, h5b⟩ := wit_case5_twoZoneExt_and_declStep_induct
  exact ⟨wit_case1_oom_compiled,
    ⟨m2, st2, pD2, pB2, R2, hTag2, hm2, hDet2, h2⟩,
    ⟨m3, st3, pD3, pB3, R3, hDen3, h3⟩,
    ⟨m4, st4, pD4, pB4, R4, hDen4, h4⟩,
    h5a, h5aPost, h5b⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``nv_addIndTotalSafe_zero_hyp
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 6. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/


#assert_std3 nv_addIndTotalSafe_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitness
