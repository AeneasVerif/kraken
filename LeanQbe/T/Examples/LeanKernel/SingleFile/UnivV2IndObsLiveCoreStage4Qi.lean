/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs `SfEnvLiveCore` Closure — Stage-4 `quot_init`/`trust_level` Preservation
  (`SingleFile/UnivV2IndObsLiveCoreStage4Qi`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2LiveCore_envMeta_of_cells`**: extracts `v2ObsEnvMetaMatch ed lkenv` from live
   `(envRaw + 32, qi0)` and `(envRaw + 36, tl0)` cells on the same memory.
2. **`v2LiveCore_addConst_qi_step`**: compiled `lk_v2_ind_add_const` stepper on
   `sfV2IndCanonPreEnv` threading `V2IndObsEnvTableAligned`, `v2ObsEnvSlotsMatch`,
   `envData'.qi = envData.qi`, and `envData'.tl = envData.tl` (reused by Stage 4 AND Stage 5!).
3. **`v2LiveCore_stage4_qiBit_of_canon`**: proves on real compiled `sfV2IndCanonPreEnv` starting
   from `V2IndObsWireSt3` + Stage-3 `v2ObsEnvMetaMatch ed3 lkenv` that compiled Stage 4
   (`lk_v2_ind_declare_ind_ctors`) preserves `v2ObsEnvMetaMatch ed4 lkenv` on `r.1 = 0#32`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCoreStage4Qi leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage4Qi

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeDeclInd
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase UnivV2IndObsStage4
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFieldBridgeBase UnivV2IndObsWireBase UnivV2IndObsWireEnv
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Public `v2LiveCore_envMeta_of_cells` & `v2LiveCore_addConst_qi_step` -/

public section

/-- Extracts `v2ObsEnvMetaMatch ed lkenv` on any `sfSafeEnvInv` memory containing live
`(envRaw + 32, qi0)` and `(envRaw + 36, tl0)` cells matching `lkenv`. -/
theorem v2LiveCore_envMeta_of_cells {envRaw : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {qi0 tl0 : BitVec 32} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    {lkenv : LkEnv}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hEd : (ed.mem (H, ext) envRaw ⋆ R1) m)
    (hCells : (cell (t := i32) (envRaw + 32#64) qi0 ⋆ cell (t := i32) (envRaw + 36#64) tl0 ⋆
      R2) m)
    (hQi : ((qi0 &&& 1#32) != 0#32) = lkenv.quotInit)
    (hTl : tl0.toNat = lkenv.trustLevel) :
    v2ObsEnvMetaMatch ed lkenv := by
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) ed.qi ⋆
      cell (t := i32) (envRaw + 36#64) ed.tl ⋆ RF) m := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp hEd
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hmEd⟩ := hEdCells
  have hEq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {G1 G2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ G1) m → (cell (t := i32) a v2 ⋆ G2) m → v1 = v2 :=
    fun ha hb => v2Obs_cell_eq_of_sep (t := i32) ha hb (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  have hQiEq : ed.qi = qi0 := hEq32 (by fperm hmEd) (by fperm hCells)
  have hTlEq : ed.tl = tl0 := hEq32 (by fperm hmEd) (by fperm hCells)
  exact ⟨hQiEq ▸ hQi, hTlEq ▸ hTl⟩

/-- Compiled `lk_v2_ind_add_const` stepper on `sfV2IndCanonPreEnv` threading
`V2IndObsEnvTableAligned`, `v2ObsEnvSlotsMatch`, `envData'.qi = envData.qi`, and
`envData'.tl = envData.tl` (reused by both Stage 4 and Stage 5!). -/
theorem v2LiveCore_addConst_qi_step
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st rt pool envRaw stRaw lh ln nAdd ciPtr nmPtr : BitVec 64}
    {te : BitVec 32} {added : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {Rown : Bag} {ci : LkConstInfo} {lkenvC : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 32 → Mem 64 → Prop}
    (hAddSpec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_add_const"
      (v2IndAddConstSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)))
    (hAddedL : added.length = 68) (hAddLt : nAdd.toNat < 68)
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hCi : LiveCInfoIn H ciPtr ci) (hCiNe : ciPtr ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ciPtr) Rown)
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenvC)
    (hSlot : v2ObsEnvSlotsMatch H envData lkenvC)
    (hErr : ∀ rc H' ext' envData' m', rc ≠ 0#32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' envData' td lctxN
        (bagAdd (v2BagOfOptPtr ciPtr) Rown)
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          F) m' →
      k rc m')
    (hOk : ∀ H' ext' envData' m',
      H ⊆_heap H' → envData'.qi = envData.qi → envData'.tl = envData.tl →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' envData' td lctxN
        (bagAdd (v2BagOfOptPtr ciPtr) Rown)
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
          array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F) m' →
      V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci) →
      v2ObsEnvSlotsMatch H' envData' (lkenvC.setConst ci) →
      k 0#32 m') :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_add_const" [i64, i64, i64] i32 (st, ciPtr, nmPtr, ()) k m := by
  refine v2Obs_call1_of_has hAddSpec ?_
  dsimp only [v2IndAddConstSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨nAdd, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩
  dsimp only
  have hUlt : nAdd.ult 68#64 = true := by simp [BitVec.ult, hAddLt]
  rw [ite_eq_right (by simp [hUlt])]
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
    ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩⟩⟩
  let RnonEnv := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown))
  have hInvS : v2HeapInv H (bagAdd envData.bag RnonEnv) := by
    have hEq : bagAdd envData.bag RnonEnv = bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown))) := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hCiR : HeapReach H (rcSupp RnonEnv) ciPtr := TwoZoneReach.root (by
    simp only [RnonEnv, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCiNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  let Fadd := td.mem (H, ext) stRaw rt pool envRaw ⋆
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ F)
  have hSpAdd : v2EnvExtSplit ext envRaw envData Fadd :=
    v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit (H := H) hPre.2.2.2.2.2.2.2.2.2.1)
      fun _ hq mx hmx => hq mx (by dsimp only [Fadd] at hmx; fperm hmx)
  have hmAdd : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆
    Fadd) m := by unfold v2IndTcSliceMem at hm0; dsimp only [Fadd]; fperm hm0
  refine v2Call1_mono (v2ObsWire_envAddConst_of_canon (pool := pool) deps api hL2Sub ro hL1Le hB128
    hPre.1 hPre.2.2.2.1 hPre.2.2.2.2.2.1 hRecAr hCi hCiR hInvS hSpAdd hmAdd hAl hSlot)
    fun arc m1 ⟨H1, ext1, envData1, hSub, hExtKeep, hExtNew, hEnv1, hAr1, hInv1, _, hm1,
      hOk1⟩ => ?_
  have hInv1' : v2HeapInv H1 (bagAdd td.bag (bagAdd envData1.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown)))) := by
    have hEq : bagAdd envData1.bag RnonEnv = bagAdd td.bag (bagAdd envData1.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown))) := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hInv1
  have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hSub.anti fun _ _ => trivial) fun _ _ _ h => h)
  have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on (S := fun _ => True) (hSub.anti fun _ _ => trivial)
        (fun _ _ _ _ => trivial) trivial (.cons hnin hc hEnt hRest)
  have hSp1 : v2ExtFramedSplit ext1 0#64 stRaw envRaw envData1 td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          F)) := by
    intro q c hq
    rcases hExtNew q c hq with ⟨hes1, rfl⟩ | ⟨hne0, hq0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes1, rfl⟩)))
    · rcases hPre.2.2.2.2.2.2.2.2.2.1 q c hq0 with h | h | h | ⟨h0, rfl⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd rfl (hne0 h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hm1Tc : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext1 envData1 td
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          F)) m1 := by
    have h1 := sep_mono (fun _ => v2_tc_mem_mono_ext (HB := H1) (extB := ext1)
      (fun q c hmem hq => hExtKeep q c (fun mx hmx => by
        dsimp only [Fadd] at hmx
        exact sep_mem_of_left (by fperm hmx) fun _ => hmem _) hq))
      (by dsimp only [Fadd] at hm1; fperm hm1 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m1)
    unfold v2IndTcSliceMem; fperm h1
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext1 envData1 td lctxN
      (bagAdd (v2BagOfOptPtr ciPtr) Rown)
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ F) m1 :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx1, hInv1', hSp1,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
       hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm1Tc⟩
  by_cases h1 : arc = 1#32
  · rw [ite_eq_left h1]; exact hErr 2#32 H1 ext1 envData1 m1 (by decide) hPre1
  · rw [ite_eq_right h1]
    by_cases h0 : arc ≠ 0#32
    · rw [ite_eq_left h0]; exact hErr 15#32 H1 ext1 envData1 m1 (by decide) hPre1
    · rw [ite_eq_right h0]
      have harc0 : arc = 0#32 := Classical.not_not.mp h0
      obtain ⟨_, hAl1, hSlot1, hQi1, hTl1⟩ := hOk1 harc0
      have hAddrA : st + 1040#64 + nAdd * 8#64 =
          st + 1040#64 + BitVec.ofNat 64 (nAdd.toNat * 8) :=
        congrArg (st + 1040#64 + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : nAdd.toNat * 8 < 2 ^ 64)])
      obtain ⟨Ra, hA1, hA2⟩ :=
        v2Obs_array64_split_idx added (st + 1040#64) nAdd.toNat (by omega) nmPtr
      refine ⟨nAdd, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1Tc; fperm hm1Tc, ?_⟩
      have hm1A : (cell64 (st + 1040#64 + nAdd * 8#64) (added[nAdd.toNat]'(by omega)) ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
           td.mem (H1, ext1) stRaw rt pool envRaw ⋆ envData1.mem (H1, ext1) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ Ra ⋆ F)) m1 := by
        rw [hAddrA]; unfold v2IndTcSliceMem v2IndTcOuterMem at hm1Tc; rw [hA1] at hm1Tc; fperm hm1Tc
      refine ⟨added[nAdd.toNat]'(by omega), _, hm1A, fun m2 hm2 => ?_⟩
      have hm2' : (cell64 (st + 256#64) nAdd ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
           td.mem (H1, ext1) stRaw rt pool envRaw ⋆ envData1.mem (H1, ext1) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆
             F)) m2 := by
        rw [hA2]; rw [hAddrA] at hm2; fperm hm2
      refine ⟨nAdd, _, hm2', ⟨nAdd, _, hm2', fun m3 hm3 => ?_⟩⟩
      have hDomAdd : ∀ q mx,
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
              array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F) mx →
          (∀ my, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆
              array64 (st + 1040#64) added ⋆ F) my → q ∈ my) → q ∈ mx := fun q mx hmx hmy =>
        v2Obs_cell64_dom_eq (st + 256#64) nAdd (nAdd + 1#64)
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F)
          mx (by unfold v2IndTcOuterMem at hmx; fperm hmx) fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 1040#64 + BitVec.ofNat 64 (nAdd.toNat * 8))
            (added[nAdd.toNat]'(by omega)) nmPtr
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ Ra ⋆ F)
            mA (by rw [hA2] at hmA; fperm hmA) fun mB hmB =>
            hmy mB (by unfold v2IndTcOuterMem; rw [hA1]; fperm hmB)
      have hSp3 := v2Obs_extSplit_dom_eq hSp1 hDomAdd
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext1 envData1 td lctxN
          (bagAdd (v2BagOfOptPtr ciPtr) Rown)
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
            array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F) m3 :=
        ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx1, hInv1', hSp3,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
           hSp3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
         by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm3⟩
      have hAl3 : V2IndObsEnvTableAligned m3 envData1 (lkenvC.setConst ci) :=
        v2Obs_envTableAligned_of_leOn hEnv1 (LkHeapLeOn.refl _ H1) hInv1 hInv1 hm1
          (by have hm3' := hPre3.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem at hm3'; fperm hm3') hAl1
      exact hOk H1 ext1 envData1 m3 hSub hQi1 hTl1 hPre3 hAl3 hSlot1

end

/-! ## 2. Private Stage-4 Walk Helpers -/

private theorem s4q_buildCnList_walk {Γc : Env}
    {st rt pool envRaw stRaw lh ln allP : BitVec 64} {te : BitVec 32}
    {seen : List (BitVec 64)} {nLim : Nat} {H0 : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {Rown : Bag} {F : Mem 64 → Prop} {onDone : BitVec 64 → Mem 64 → Prop} {onOom : Mem 64 → Prop}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hCons : Γc.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hAllNe : allP ≠ 0#64) (hSeenL : seen.length = 64) (hLimLe : nLim ≤ 64)
    (hSeenOk : ∀ j (_hj : j < nLim) (hjl : j < seen.length),
      ∃ nm, LiveNameIn H0 (seen[j]'hjl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) (seen[j]'hjl))
    (hOom : ∀ m', onOom m') :
    let RkeepE := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr allP) Rown))
    ∀ (k : Nat) (ci cnP : BitVec 64) (acc : List LkName) (H : LkHeapMap) (m : Mem 64),
      ci.toNat ≤ k → ci.toNat ≤ nLim →
      LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H →
      LiveLpsIn H cnP acc →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cnP) (bagAdd (v2BagOfOptPtr allP) Rown))
        (array64 (st + 1584#64) seen ⋆ F) m →
      (∀ (cnF : BitVec 64) (cnNms : List LkName) (HF : LkHeapMap) (mF : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 HF →
        LiveLpsIn HF cnF cnNms →
        v2IndTcPre st rt pool envRaw stRaw lh ln te HF ext ed td lctxN
          (bagAdd (v2BagOfOptPtr cnF) (bagAdd (v2BagOfOptPtr allP) Rown))
          (array64 (st + 1584#64) seen ⋆ F) mF →
        onDone cnF mF) →
      v2IndBuildCnListLoop Γc st rt allP onDone onOom k ci cnP m := by
  let RkeepE := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr allP) Rown))
  dsimp only
  intro k; induction k with
  | zero =>
    intro ci cnP acc H m hk _ hLe0 hCnL hPre hDone
    have h0 : ci.toNat = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨by simp [BitVec.ult, h0], hDone cnP acc H m hLe0 hCnL hPre⟩
  | succ k ih =>
    intro ci cnP acc H m hk hciLe hLe0 hCnL hPre hDone
    unfold v2IndBuildCnListLoop
    by_cases hgt : (0#64 : BitVec 64).ult ci = true
    · rw [ite_eq_left hgt]
      have hPos : 0 < ci.toNat := by simpa [BitVec.ult] using hgt
      have hjN : (ci - 1#64).toNat = ci.toNat - 1 :=
        BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)
      have hjl : (ci - 1#64).toNat < seen.length := by omega
      have hAddr : st + 1584#64 + (ci - 1#64) * 8#64 =
          st + 1584#64 + BitVec.ofNat 64 ((ci - 1#64).toNat * 8) :=
        congrArg (st + 1584#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
      obtain ⟨Rs, hS1, _⟩ := v2Obs_array64_split_idx seen (st + 1584#64) (ci - 1#64).toNat hjl 0#64
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨seen[(ci - 1#64).toNat]'hjl, _, by
        rw [hAddr]; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; rw [hS1] at hm; fperm hm, ?_⟩
      obtain ⟨nm0, hNm0, hNmR0⟩ := hSeenOk (ci - 1#64).toNat (by omega) hjl
      have hLe0_k : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown))) H0 H :=
        hLe0.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hNmH := liveNameIn_mono_on hLe0_k (heapClosed_reach H0 _) hNmR0 hNm0
      have hNmNe : seen[(ci - 1#64).toNat]'hjl ≠ 0#64 := v2_pos_liveName_ne_zero hNmH
      have hNmRH : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cnP) (bagAdd (v2BagOfOptPtr allP) Rown))))))
          (seen[(ci - 1#64).toNat]'hjl) :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k
            (fun _ hq => TwoZoneReach.root hq) _ hNmR0)
      refine ⟨_, v2_pos_inc_step hInc hNmNe hPre (v2_liveName_liveObj hNmH) (Or.inr (Or.inr hNmRH))
        fun m1 hLe1 hPre1 => ?_, fun _ _ h => h⟩
      let H1 := H.incAtN (seen[(ci - 1#64).toNat]'hjl) 1
      have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
      have hCnNe : cnP ≠ 0#64 := (v2_liveLps_liveObj hCnL).1
      let Rrest := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr allP) Rown)))
      have hInvC : v2HeapInv H1 (rcAdd1 (rcAdd1 Rrest (seen[(ci - 1#64).toNat]'hjl)) cnP) := by
        have hEq : rcAdd1 (rcAdd1 Rrest (seen[(ci - 1#64).toNat]'hjl)) cnP =
            bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr (seen[(ci - 1#64).toNat]'hjl))
                (bagAdd (v2BagOfOptPtr cnP) (bagAdd (v2BagOfOptPtr allP) Rown))))) := by
          funext q; simp only [Rrest, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hNmNe, ite_eq_right hCnNe]; simp only [bagSingle]
          split <;> split <;> omega
        exact hEq ▸ hPre1.2.2.2.2.2.2.2.2.1
      have hNm1 := liveNameIn_mono_on hLe1 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k
            (fun _ hq => TwoZoneReach.root hq) _ hNmR0)) hNmH
      have hCn1 := liveLpsIn_mono_on hLe1 (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCnNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hCnL
      refine v2Obs_call1_of_has hCons ⟨H1, ext, Rrest, nm0, acc,
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext ed td
          (array64 (st + 1584#64) seen ⋆ F),
        hInvC, hPre1.2.2.2.2.2.2.2.2.2.2.1, hNm1, hCn1, hm1,
        fun node H2 m2 hLe12 hInv2 hNodeL hm2 => ?_⟩
      dsimp only
      by_cases hn0 : node = 0#64
      · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hInv2
        have hInv2D : v2HeapInv H2 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) Rown))) allP) := by
          have hEq : Rrest = rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rown))) allP := by
            funext q; simp only [Rrest, rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hAllNe,
              bagSingle]; split <;> omega
          exact hEq ▸ hInv2
        have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H2 ext ed td
            (array64 (st + 1584#64) seen ⋆ F)) :=
          fun q c hq mx hmx => hPre1.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H2) (HB := H1))
              (by unfold v2IndTcSliceMem at hmx; fperm hmx)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H2) (HB := H1)) (by fperm h1)
            unfold v2IndTcSliceMem; fperm h2)
        have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H2 ext ed td
              (array64 (st + 1584#64) seen ⋆ F)) m2 := by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H2))
            (by unfold v2IndTcSliceMem at hm2; fperm hm2)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H2)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2
        exact ⟨_, hDec (rt, allP, ()) m2 _ _ (v2HeapInv_dec hFr2 hInv2D hm2'
          fun _ _ m3 _ _ _ _ => hOom m3), fun _ _ h => h⟩
      · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hInv2
        have hInv2' : v2HeapInv H2 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfOptPtr allP) Rown))))) := by
          have hEq : rcAdd1 Rrest node = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfOptPtr allP) Rown)))) := by
            funext q; simp only [Rrest, rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hn0,
              bagSingle]; split <;> omega
          exact hEq ▸ hInv2
        have hPre2 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr allP) Rown)
          hPre1 (hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega) hInv2' hm2
        have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H2 :=
          LkHeapLeOn.trans hLe0 (LkHeapLeOn.trans
            (hLe1.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
                (fun _ hq => TwoZoneReach.root hq) p hp))
            (hLe12.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                (LkHeapLeOn.trans hLe0 (hLe1.anti fun p' hp' => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
                    (fun _ hq => TwoZoneReach.root hq) p' hp')))
                (fun _ hq => TwoZoneReach.root hq) p hp)))
        exact ih (ci - 1#64) node (nm0 :: acc) H2 m2 (by omega) (by omega) hLe02 (hNodeL hn0)
          hPre2 hDone
    · rw [ite_eq_right hgt]; exact hDone cnP acc H m hLe0 hCnL hPre

private theorem s4q_arityLoop_walk {Γc : Env} {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hLh : LkLiveHeapInv rt H m) :
    ∀ (e : LkExpr) (p ar : BitVec 64) (onDone : BitVec 64 → Mem 64 → Prop),
      LiveExprIn H p e → ar.toNat + v2ForallArity e < 2 ^ 64 →
      onDone (ar + BitVec.ofNat 64 (v2ForallArity e)) m →
      v2IndCtorArityLoop Γc onDone (v2ForallArity e) p ar m := by
  intro e; induction e with
  | forallE un d b bi _ ihb =>
    intro p ar onDone hLive hBd hDone
    have hLive' := hLive
    rcases hLive' with ⟨_, _, bdP, hcPi, _, _, hBdL⟩
    have ⟨_, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh hLive
    have ht7 : tag = 7#32 := hTagIff.mpr ⟨un, d, b, bi, rfl⟩
    have hArS : v2ForallArity (.forallE un d b bi) = v2ForallArity b + 1 := by
      simp [v2ForallArity]; omega
    rw [hArS] at hDone ⊢; unfold v2IndCtorArityLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 0#32 ∧ m' = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcPi.2.1]; exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ => ?_
    cases hsc; cases hm'; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = tag ∧ m' = m) hTag hTagSpec)
      fun t m2 ⟨ht, hm2⟩ => ?_
    cases ht; cases hm2; rw [ht7, ite_eq_right (by decide)]
    refine v2Obs_call1_of_has hGet (hGetBd (by decide) m hLh _ _ ?_)
    have hAr1 : (ar + 1#64) + BitVec.ofNat 64 (v2ForallArity b) =
        ar + BitVec.ofNat 64 (v2ForallArity b + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : ar.toNat + 1 < 2 ^ 64 := by omega
      have h2 : v2ForallArity b < 2 ^ 64 := by omega
      have h3 : v2ForallArity b + 1 < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]; omega
    exact ihb bdP (ar + 1#64) onDone hBdL (by
      rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : ar.toNat + 1 < 2 ^ 64)]; omega)
      (hAr1.symm ▸ hDone)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro p ar onDone hLive _ hDone
    have hScF := (v2Obs_liveExpr_ctor_s1 hLive).2.1
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh hLive
    have htNe : tag ≠ 7#32 := fun h7 => by obtain ⟨_, _, _, _, heq⟩ := hTagIff.mp h7; cases heq
    dsimp only [v2ForallArity, v2IndCtorArityLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 0#32 ∧ m' = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hScF]; exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ => ?_
    cases hsc; cases hm'; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = tag ∧ m' = m) hTag
      hTagSpec) fun t m2 ⟨ht, hm2⟩ => ?_
    cases ht; cases hm2
    exact ⟨htNe, by simpa [v2ForallArity, BitVec.add_zero] using hDone⟩

private theorem s4q_declOneCtor_step
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st rt pool envRaw stRaw lh ln lparams nparams indName cs cnmP ctyP cidx nAdd ar : BitVec 64}
    {te : BitVec 32} {added : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {Rown : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor} {lkenvC : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    {onNext : BitVec 64 → Mem 64 → Prop}
    (hCal : V2IndObsStage4Callees rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hnpLe : nparams.toNat ≤ 16) (hAddL : added.length = 68) (hAddLt : nAdd.toNat < 68)
    (hcidxLe : cidx.toNat ≤ 64) (harLo : nparams.toNat ≤ ar.toNat)
    (harHi : ar.toNat ≤ nparams.toNat + 64)
    (hLpsH : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) lparams)
    (hIndH : LiveNameIn H indName lkIt.name)
    (hIndR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hCnmL : LiveNameIn H cnmP c0.name)
    (hCnmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) cnmP)
    (hCtyL : LiveExprIn H ctyP c0.type)
    (hCtyR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) ctyP)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvC)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvC)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOk : ∀ (cv' : LkConstructorVal) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (m' : Mem 64),
      ed'.qi = ed.qi → ed'.tl = ed.tl →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' ed' td lctxN Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
          array64 (st + 1040#64) (added.set nAdd.toNat cnmP) ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ F) m' →
      V2IndObsEnvTableAligned m' ed' (lkenvC.setConst (.ctorInfo cv')) →
      v2ObsEnvSlotsMatch H' ed' (lkenvC.setConst (.ctorInfo cv')) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) "lk_ctor_get" [i64, i32] i64
        (cs, 1#32, ()) onNext m') :
    v2IndDeclOneCtor (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt cs cidx cnmP ctyP ar Q onNext m := by
  unfold v2IndDeclOneCtor
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  rcases hCal with ⟨_, _, _, hAddSpec, hInc, hDec, _, _, _, _, _, _, _, hBox, hCval, _, _, _,
    hCtorMk, hCtorU, hCiCtor, _⟩
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hCnmNe : cnmP ≠ 0#64 := v2_pos_liveName_ne_zero hCnmL
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLpsH).1
  have hIndNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndH
  have hCtyNe : ctyP ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hCtyL).1
  refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩
  dsimp only
  rw [ite_eq_right (by simp [BitVec.ult]; omega)]
  have hNfNat : (ar - nparams).toNat = ar.toNat - nparams.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr harLo)
  refine ⟨_, v2_pos_inc_step hInc hCnmNe hPre (v2_liveName_liveObj hCnmL)
    (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnmR)))
    fun m1 hLe1 hPre1 => ?_, fun _ _ h => h⟩
  let H1 := H.incAtN cnmP 1
  refine ⟨lparams, _, by
      have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm1
      fperm hm1, ?_⟩
  have hLps1 := liveLpsIn_mono_on hLe1 (heapClosed_reach H _)
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR)
    hLpsH
  have hLpsR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cnmP) Rown))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe1 (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR))
  refine ⟨_, v2_pos_inc_step hInc hLpsNe hPre1 (v2_liveLps_liveObj hLps1).2 (Or.inr (Or.inr hLpsR1))
    fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
  let H2 := H1.incAtN lparams 1
  have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H2 :=
    LkHeapLeOn.trans (hLe1.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe1.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
    hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hCty2 := liveExprIn_mono_on hLe02_k (heapClosed_reach H _) hCtyR hCtyL
  have hCtyR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr cnmP) Rown)))))) ctyP :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k (fun _ hq => TwoZoneReach.root hq)
        ctyP hCtyR)
  refine ⟨_, v2_pos_inc_step hInc hCtyNe hPre2 (liveExprIn_liveObjAtH hCty2)
      (Or.inr (Or.inr hCtyR2))
    fun m3 hLe23 hPre3 => ?_, fun _ _ h => h⟩
  let H3 := H2.incAtN ctyP 1
  have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H3 :=
    LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hLe03_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
    hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hPre3' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cnmP) (bagAdd
    (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr ctyP) Rown)))
    (fun q => by simp only [bagAdd]; omega) hPre3
  refine ⟨lparams, _, by
      have hm3 := hPre3'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm3
      fperm hm3, ?_⟩
  refine ⟨_, v2_cc_cval_mk_step hCval hCnmNe hLpsNe hCtyNe hPre3'
    (liveNameIn_mono_on hLe03_k (heapClosed_reach H _) hCnmR hCnmL)
    (liveLpsIn_mono_on hLe03_k (heapClosed_reach H _) hLpsR hLpsH)
    (liveExprIn_mono_on hLe03_k (heapClosed_reach H _) hCtyR hCtyL)
    fun cvP H4 m4 hLe34 hCvL hPre4 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hcv0 : cvP = 0#64
  · rw [ite_eq_left hcv0]; exact hErrQ 15#32 m4 (by decide)
  · rw [ite_eq_right hcv0]
    have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H4 :=
      LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03 (fun _ hq => TwoZoneReach.root hq)
          p hp))
    have hLe04_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H4 :=
      hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; fperm hm4, ?_⟩
    have hInd4 := liveNameIn_mono_on hLe04_k (heapClosed_reach H _) hIndR hIndH
    have hIndR4 : HeapReach H4 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cvP) Rown))))) indName :=
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k (fun _ hq => TwoZoneReach.root hq)
          indName hIndR)
    refine ⟨_, v2_pos_inc_step hInc hIndNe hPre4 (v2_liveName_liveObj hInd4)
      (Or.inr (Or.inr hIndR4)) fun m5 hLe45 hPre5 => ?_, fun _ _ h => h⟩
    let H5 := H4.incAtN indName 1
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H5 :=
      LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq => TwoZoneReach.root hq)
          p hp))
    have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5, ?_⟩
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bci mx => bci = lkBox cidx ∧ mx = m5) hBox
      ⟨rfl, rfl⟩) fun bci mx ⟨hbci, hmx⟩ => ?_
    cases hbci; cases hmx
    refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bnp mx => bnp = lkBox nparams ∧ mx = m5) hBox
      ⟨rfl, rfl⟩) fun bnp mx ⟨hbnp, hmx⟩ => ?_
    cases hbnp; cases hmx
    refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bnf mx => bnf = lkBox (ar - nparams) ∧
      mx = m5) hBox ⟨rfl, rfl⟩) fun bnf mx ⟨hbnf, hmx⟩ => ?_
    cases hbnf; cases hmx
    let Rall0 := bagAdd td.bag (bagAdd ed.bag Rkeep)
    have hInvC : v2HeapInv H5 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rall0 cvP) indName)
        (lkBox cidx)) (lkBox nparams)) (lkBox (ar - nparams))) := by
      have h1 := v2_di_add_box_scalar (ar - nparams) (v2_di_add_box_scalar nparams
        (v2_di_add_box_scalar cidx hPre5.2.2.2.2.2.2.2.2.1))
      have hEq : rcAdd1 (rcAdd1 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr cvP) Rown)))))
          (lkBox cidx)) (lkBox nparams)) (lkBox (ar - nparams)) =
          rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rall0 cvP) indName)
            (lkBox cidx)) (lkBox nparams)) (lkBox (ar - nparams)) := by
        funext q; simp only [Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hcv0, ite_eq_right hIndNe]; simp only [bagSingle]
        split <;> split <;> split <;> split <;> split <;> omega
      exact hEq ▸ h1
    have hCv5 := liveCValIn_mono_on hLe45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcv0]
      simp only [bagSingle, ↓reduceIte]; omega)) (hCvL hcv0)
    have hInd5 := liveNameIn_mono_on hLe45 (heapClosed_reach H4 _)
      (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k (fun _ hq => TwoZoneReach.root hq)
          indName hIndR)) hInd4
    refine v2Obs_call1_of_has hCtorMk ⟨H5, ext, Rall0, ⟨c0.name, lps, c0.type⟩, lkIt.name,
      cidx.toNat, nparams.toNat, (ar - nparams).toNat,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext ed td
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ F),
      hInvC, hPre5.2.2.2.2.2.2.2.2.2.2.1, hCv5, hInd5,
      v2_di_liveNat_lkBox cidx (by omega), v2_di_liveNat_lkBox nparams (by omega),
      v2_di_liveNat_lkBox (ar - nparams) (by omega), hm5, fun cv0 H6 m6 hLe56 hInv6 hCv0L hm6 => ?_⟩
    dsimp only
    have hInv6' : v2HeapInv H6 (bagAdd (v2BagOfOptPtr cv0) Rall0) := by
      by_cases h0 : cv0 = 0#64
      · rw [ite_eq_left h0] at hInv6
        have hEq : Rall0 = bagAdd (v2BagOfOptPtr cv0) Rall0 := by
          funext q; simp only [h0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hEq ▸ hInv6
      · rw [ite_eq_right h0] at hInv6
        have hEq : rcAdd1 Rall0 cv0 = bagAdd (v2BagOfOptPtr cv0) Rall0 := by
          funext q; simp only [rcAdd1, v2BagOfOptPtr, ite_eq_right h0, bagAdd, bagSingle]
          split <;> omega
        exact hEq ▸ hInv6
    have hFr6 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H6 ext ed td
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ F)) :=
      fun q c hq mx hmx => hPre5.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H6) (HB := H5))
          (by unfold v2IndTcSliceMem at hmx; fperm hmx)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H6) (HB := H5)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2)
    have hm6' : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H6 ext ed td
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
            cell64 (st + 64#64) indName ⋆ F)) m6 := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H5) (HB := H6))
        (by unfold v2IndTcSliceMem at hm6; fperm hm6)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H5) (HB := H6)) (by fperm h1)
      unfold v2IndTcSliceMem; fperm h2
    refine v2Obs_call1_of_has hCtorU ⟨rt, H6, ext, Rall0,
      ⟨⟨c0.name, lps, c0.type⟩, lkIt.name, cidx.toNat, nparams.toNat, (ar - nparams).toNat, false⟩,
      _,
      by by_cases h0 : cv0 = 0#64
         · exact Or.inl h0
         · exact Or.inr ⟨(hCv0L h0).1, (hCv0L h0).2⟩,
      hInv6', hFr6, hm6', fun H7 m7 hLe67 hInv7 hCv1L hm7 => ?_⟩
    dsimp only
    by_cases hcv1 : cv0 = 0#64
    · rw [ite_eq_left hcv1]; exact hErrQ 15#32 m7 (by decide)
    · rw [ite_eq_right hcv1]
      obtain ⟨cv', _, hCv'L⟩ := hCv1L hcv1
      have hInv7' : v2HeapInv H7 (rcAdd1 Rall0 cv0) := by
        have hEq : bagAdd (v2BagOfOptPtr cv0) Rall0 = rcAdd1 Rall0 cv0 := by
          funext q; simp only [rcAdd1, v2BagOfOptPtr, ite_eq_right hcv1, bagAdd, bagSingle]
          split <;> omega
        exact hEq ▸ hInv7
      have hFr7 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H7 ext ed td
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
            cell64 (st + 64#64) indName ⋆ F)) :=
        fun q c hq mx hmx => hFr6 q c hq mx (by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H7) (HB := H6))
            (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H7) (HB := H6)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2)
      have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H7 ext ed td
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ F)) m7 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H6) (HB := H7))
          (by unfold v2IndTcSliceMem at hm7; fperm hm7)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H6) (HB := H7)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2
      refine v2Obs_call1_of_has hCiCtor ⟨H7, ext, Rall0, cv', _, hInv7', hFr7, hCv'L, hm7',
        fun cci H8 m8 hLe78 hInv8 hCciL hm8 => ?_⟩
      dsimp only
      by_cases hcci0 : cci = 0#64
      · rw [ite_eq_left hcci0]; exact hErrQ 15#32 m8 (by decide)
      · rw [ite_eq_right hcci0]; rw [ite_eq_right hcci0] at hInv8
        have hLe58 : LkHeapLeOn (HeapReach H5 (rcSupp Rall0)) H5 H8 :=
          LkHeapLeOn.trans hLe56 (LkHeapLeOn.trans
            (hLe67.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe56
                (fun _ hq => TwoZoneReach.root hq) p hp))
            (hLe78.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H5 _)
              (LkHeapLeOn.trans hLe56 (hLe67.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe56
                  (fun _ hq => TwoZoneReach.root hq) p' hp')))
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLe08 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H8 :=
          LkHeapLeOn.trans hLe05 (hLe58.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hInv8' : v2HeapInv H8 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cci) Rown)))) := by
          have hEq : rcAdd1 Rall0 cci = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cci) Rown))) := by
            funext q; simp only [Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hcci0,
              bagSingle]; split <;> omega
          exact hEq ▸ hInv8
        have hm8' : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext ed td
              (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆
                array64 (st + 1040#64) added ⋆ cell64 (st + 40#64) lparams ⋆
                cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ F)) m8 := by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H7) (HB := H5))
            (by unfold v2IndTcSliceMem at hm8; fperm hm8)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H7) (HB := H5)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2
        have hPre8 := v2_cc_tcPre_of_baseStep (restBase := Rown) hPre5 hLe58 hInv8' hm8'
        have hAl8 := v2Obs_al_of_tcPre hPre hPre8
          (hLe08.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl
        have hSlot8 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hInv8'.1.1 hLe08 hSlot
        have hF8Eq : ∀ naV addV,
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ F) =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
              (cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ F)) := fun _ _ => by
          funext mx; apply propext; constructor <;> intro h <;> fperm h
        refine v2LiveCore_addConst_qi_step (pool := pool) deps api hL2Sub ro hL1Le hB128 hAddSpec
          hAddL hAddLt (fun _ h => by cases h) (hCciL hcci0) hcci0 (hF8Eq nAdd added ▸ hPre8)
          hAl8 hSlot8
          (fun rc _ _ _ _ hrc hPre9 =>
            ⟨_, v2_pos_dec_extra_step hDec hcci0 hPre9 fun _ _ m10 _ _ =>
              by rw [ite_eq_left hrc]; exact hErrQ rc m10 hrc, fun _ _ h => h⟩)
          fun H9 ext9 ed9 m9 hSub89 hQi9 hTl9 hPre9 hAl9 hSlot9 => ?_
        refine ⟨_, v2_pos_dec_extra_step hDec hcci0 hPre9 fun _ H10 m10 hLe910 hPre10 => ?_,
          fun _ _ h => h⟩
        rw [ite_eq_right (by decide : ¬ (0#32 ≠ 0#32))]
        have hPre10' := (hF8Eq (nAdd + 1#64) (added.set nAdd.toNat cnmP)).symm ▸ hPre10
        have hLe010_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H10 :=
          LkHeapLeOn.trans (hLe08.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (LkHeapLeOn.trans (hSub89.anti fun _ _ => trivial)
              (hLe910.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _)
                  (LkHeapLeOn.trans (hLe08.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) (hSub89.anti fun _ _ => trivial))
                  (fun _ hq => TwoZoneReach.root hq) p hp)))
        have hAl10 := v2Obs_al_of_tcPre hPre9 hPre10
          (hLe910.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl9
        have hSlot10 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre9.2.2.2.1
          hPre10.2.2.2.2.2.2.2.2.1.1.1
          (hLe910.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hSlot9
        exact hOk cv' H10 ext9 ed9 m10 hQi9 hTl9 hLe010_k hPre10' hAl10 hSlot10

private theorem s4q_declCtorsLoop_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st rt pool envRaw stRaw lh ln lparams nparams indName : BitVec 64} {te : BitVec 32}
    {H0 : LkHeapMap} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {Rown : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {lkenv : LkEnv}
    {F : Mem 64 → Prop}
    (hCal : V2IndObsStage4Callees rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hnpLe : nparams.toNat ≤ 16)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hLpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) lparams)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
    let Q_qi : Post [i32] := fun r m4 => r.1 = 0#32 →
      ∀ envRaw' H4 ext4 ed4 R_c R_e,
        (cell64 (st + 16#64) envRaw' ⋆ R_c) m4 →
        sfSafeEnvInv (H4, ext4) envRaw' ed4 →
        (ed4.mem (H4, ext4) envRaw' ⋆ R_e) m4 →
        v2ObsEnvMetaMatch ed4 lkenv
    ∀ (rem : List LkConstructor) (cs cidx nAdd : BitVec 64) (added : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (lkenvC : LkEnv) (m : Mem 64),
      rem.length ≤ 64 → nAdd.toNat + rem.length ≤ 68 → added.length = 68 →
      cidx.toNat + rem.length ≤ 64 →
      (∀ c ∈ rem, c ∈ lkIt.ctors) →
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) rem cs →
      HeapReach H (rcSupp Rkeep) cs →
      v2ObsEnvMetaMatch ed lkenv →
      V2IndObsEnvTableAligned m ed lkenvC → v2ObsEnvSlotsMatch H ed lkenvC →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ F) m →
      v2IndDeclareCtorsLoop Γc st rt Q_qi rem.length cs cidx m := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  have hCal' := hCal
  rcases hCal' with ⟨_, _, _, _, _, _, hIsSc, hTag, hGet, hCtorNm, hCtorTy, _, _, _, _, _, _, _,
    _, _, _, _⟩
  dsimp only
  intro rem; induction rem with
  | nil =>
    intro cs cidx nAdd added H ext ed lkenvC m _ _ _ _ _ _ hCsL _ hMeta _ _ hPre
    have hCs1 : cs = 1#64 := hCsL; subst hCs1
    unfold v2IndDeclareCtorsLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 1#32 ∧ mx = m) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc mx ⟨hsc, hmx⟩ => ?_
    cases hsc; cases hmx
    refine ⟨by decide, fun _ envRaw' H4 ext4 ed4 R_c R_e hCell hEnv4 hEd4 => ?_⟩
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hEqEnv : envRaw' = envRaw :=
      Option.some.inj ((loadVal_cell64 hCell).symm.trans
        (loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm)))
    subst envRaw'
    have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) ed.qi ⋆
        cell (t := i32) (envRaw + 36#64) ed.tl ⋆ RF) m := by
      obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp (by
        unfold v2IndTcSliceMem at hm; fperm hm : (ed.mem (H, ext) envRaw ⋆ _) m)
      unfold LkDecodeEnvData.mem at hEm
      by_cases hes : ed.es = 0#64
      · rw [ite_eq_left hes] at hEm
        have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
        unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
      · rw [ite_eq_right hes, (hPre.2.2.2.1.2.2 hes).2.2.2.2.2.1] at hEm
        have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
        unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    obtain ⟨RF, hmEd⟩ := hEdCells
    exact v2LiveCore_envMeta_of_cells hEnv4 hEd4 hmEd hMeta.1 hMeta.2
  | cons c0 restC ih =>
    intro cs cidx nAdd added H ext ed lkenvC m hremL hnAdd hAddL hcSum hMem hLe0 hCsL hCsR
      hMeta hAl hSlot hPre
    rcases hCsL with ⟨c0P, tlP, hcCons, ⟨cnmP, ctyP, hcCtor, hCnmL, hCtyL⟩, hTlL⟩
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have ⟨eC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by simp)
    have ⟨eTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
    have ⟨eCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by simp) (by simp)
    have ⟨eCty, _, hGetCty, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by simp) (by simp)
    have hCnmR : HeapReach H (rcSupp Rkeep) cnmP :=
      TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eCnm
    have hCtyR : HeapReach H (rcSupp Rkeep) ctyP :=
      TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eCty
    have hTlR : HeapReach H (rcSupp Rkeep) tlP := TwoZoneReach.step hCsR eTl
    have hAr0 := hArOk c0 (hMem c0 List.mem_cons_self)
    unfold v2IndDeclareCtorsLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 0#32 ∧ mx = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcCons.2.1]; exact ⟨rfl, rfl⟩))
      fun sc mx ⟨hsc, hmx⟩ => ?_
    cases hsc; cases hmx; rw [ite_eq_right (by decide)]
    refine v2Obs_call1_of_has hGet (hGetC0 (by decide) m hLh _ _ ?_)
    refine v2Obs_call1_of_has hCtorNm (hGetCnm m hLh _ _ ?_)
    refine v2Obs_call1_of_has hCtorTy (hGetCty m hLh _ _ ?_)
    refine ⟨v2ForallArity c0.type, s4q_arityLoop_walk hIsSc hTag hGet hLh c0.type ctyP 0#64 _
      hCtyL (by simp; omega) ?_⟩
    have hArBv : (0#64 + BitVec.ofNat 64 (v2ForallArity c0.type)).toNat =
        v2ForallArity c0.type := by
      simp [Nat.mod_eq_of_lt (by omega : v2ForallArity c0.type < 2 ^ 64)]
    dsimp only
    refine s4q_declOneCtor_step deps api hL2Sub ro hL1Le hB128 hCal hnpLe hAddL
      (by simp at hnAdd; omega) (by simp at hcSum; omega) (by rw [hArBv]; exact hAr0.1)
      (by rw [hArBv]; exact hAr0.2)
      (liveLpsIn_mono_on hLe0 (heapClosed_reach H0 _) hLpsR0 hLps0)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
        lparams hLpsR0)
      (liveNameIn_mono_on hLe0 (heapClosed_reach H0 _) hIndNmR0 hIndNm0)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
        indName hIndNmR0)
      hCnmL hCnmR hCtyL hCtyR hPre hAl hSlot (fun _ _ hrc h0 => absurd h0 hrc)
      fun cv' H' ext' ed' m' hQi' hTl' hLe' hPre' hAl' hSlot' => ?_
    have hm' := hPre'.2.2.2.2.2.2.2.2.2.2.2
    have hLh' : LkLiveHeapInv rt H' m' :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm') hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hcCons' := lkTwoZoneCtor_monoOn hLe'.to_lkHeapMonoOn hCsR hcCons
    have ⟨_, _, _, hGetTl'⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons' (k := 1) (by simp) (by simp)
    refine v2Obs_call1_of_has hGet (hGetTl' (by decide) m' hLh' _ _ ?_)
    have hna1 : (nAdd + 1#64).toNat = nAdd.toNat + 1 := by
      rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : nAdd.toNat + 1 < 2 ^ 64)]
    have hc1 : (cidx + 1#64).toNat = cidx.toNat + 1 := by
      rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : cidx.toNat + 1 < 2 ^ 64)]
    exact ih tlP (cidx + 1#64) (nAdd + 1#64) (added.set nAdd.toNat cnmP) H' ext' ed'
      (lkenvC.setConst (.ctorInfo cv')) m' (by simp at hremL; omega)
      (by simp at hnAdd; rw [hna1]; omega) (by simp [hAddL])
      (by simp at hcSum; rw [hc1]; omega)
      (fun c hc => hMem c (List.mem_cons_of_mem _ hc))
      (LkHeapLeOn.trans hLe0 (hLe'.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
          p hp))
      (v2Obs_listRealizes_monoOn_s1
        (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
        hLe' (heapClosed_reach H _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe' (heapClosed_reach H _) hq) hTlR hTlL)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
        tlP hTlR)
      ⟨by rw [hQi']; exact hMeta.1, by rw [hTl']; exact hMeta.2⟩
      hAl' hSlot' hPre'

private theorem s4q_declIndTail_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy nindices allP cnList : BitVec 64}
    {te isRec' isImp' isK' hasPrj' hasEta' hasLE' : BitVec 32}
    {added0 : List (BitVec 64)} {HC : LkHeapMap} {ext3 : AllocMap}
    {ed3 : LkDecodeEnvData} {td3 : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {Rown : Bag} {lps cnNms : List LkName} {lkIt : LkInductiveType} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {mC : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsStage4Callees rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (haddL : added0.length = 68)
    (hall0 : allP ≠ 0#64) (hLpsC : LiveLpsIn HC lparams lps)
    (hLpsRC : HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) lparams)
    (hIndC : LiveNameIn HC indName lkIt.name)
    (hIndRC : HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hOrigC : LiveExprIn HC origTy lkIt.type)
    (hOrigRC : HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) origTy)
    (hAllLC : LiveLpsIn HC allP [lkIt.name]) (hCnLC : LiveLpsIn HC cnList cnNms)
    (hPreC : v2IndTcPre st rt pool envRaw stRaw lh ln te HC ext3 ed3 td3 lctxN
      (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown))
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) 0#64 ⋆ array64 (st + 1040#64) added0 ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
        cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
        cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
        cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ F) mC)
    (hAlC : V2IndObsEnvTableAligned mC ed3 lkenv) (hSlotC : v2ObsEnvSlotsMatch HC ed3 lkenv)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkTail : ∀ (iv' : LkInductiveVal) (HL : LkHeapMap) (extL : AllocMap)
      (edL : LkDecodeEnvData) (mL : Mem 64),
      edL.qi = ed3.qi → edL.tl = ed3.tl →
      LkHeapLeOn (HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown))) HC HL →
      v2IndTcPre st rt pool envRaw stRaw lh ln te HL extL edL td3 lctxN Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
          array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
          cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
          cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ F) mL →
      V2IndObsEnvTableAligned mL edL (lkenv.setConst (.inductInfo iv')) →
      v2ObsEnvSlotsMatch HL edL (lkenv.setConst (.inductInfo iv')) →
      v2Rd64 (st + 80#64) (fun ctors m' =>
        ∃ k, v2IndDeclareCtorsLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
          st rt Q k ctors 0#64 m') mL) :
    v2IndDeclIndTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt allP Q cnList mC := by
  rcases hCal with ⟨_, _, _, hAddSpec, hInc, hDec, _, _, _, _, _, _, _, hBox, hCval, hIvMk,
    hIvFin, hCiInd, _, _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  let RkeepE := bagAdd ed3.bag Rkeep
  let Rall0 := bagAdd td3.bag RkeepE
  let Ffull (naV : BitVec 64) (addV : List (BitVec 64)) :=
    cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
    cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
    cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ F
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndC
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLpsC).1
  have hOrigNe : origTy ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hOrigC).1
  have hCnNe : cnList ≠ 0#64 := (v2_liveLps_liveObj hCnLC).1
  unfold v2IndDeclIndTail
  refine ⟨indName, _, by
      have hm := hPreC.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm, ?_⟩
  have hIndRa : HeapReach HC (rcSupp (bagAdd td3.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndRC
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPreC (v2_liveName_liveObj hIndC)
    (Or.inr (Or.inr hIndRa)) fun mD hLeCD hPreD => ?_, fun _ _ h => h⟩
  let HD := HC.incAtN indName 1
  refine ⟨lparams, _, by
      have hm := hPreD.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm, ?_⟩
  have hLpsD := liveLpsIn_mono_on hLeCD (heapClosed_reach HC _)
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsRC) hLpsC
  have hLpsRD : HeapReach HD (rcSupp (bagAdd td3.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr allP)
        (bagAdd (v2BagOfOptPtr cnList) Rown))))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCD (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLpsRC))
  refine ⟨_, v2_pos_inc_step hInc hLpsNe hPreD (v2_liveLps_liveObj hLpsD).2 (Or.inr (Or.inr hLpsRD))
    fun mE hLeDE hPreE => ?_, fun _ _ h => h⟩
  let HE := HD.incAtN lparams 1
  have hLeCE : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))))) HC HE :=
    LkHeapLeOn.trans (hLeCD.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hLeDE.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach HC _)
          (hLeCD.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  refine ⟨origTy, _, by
      have hm := hPreE.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm, ?_⟩
  have hOrigE := liveExprIn_mono_on hLeCE (heapClosed_reach HC _)
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hOrigRC) hOrigC
  have hOrigRE : HeapReach HE (rcSupp (bagAdd td3.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr indName)
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCE (fun _ hq => TwoZoneReach.root hq)
        origTy (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hOrigRC))
  refine ⟨_, v2_pos_inc_step hInc hOrigNe hPreE (liveExprIn_liveObjAtH hOrigE)
    (Or.inr (Or.inr hOrigRE)) fun mF hLeEF hPreF => ?_, fun _ _ h => h⟩
  let HF := HE.incAtN origTy 1
  have hLeCF : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))))) HC HF :=
    LkHeapLeOn.trans hLeCE (hLeEF.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCE (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hPreF' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName) (bagAdd
    (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr origTy) (bagAdd (v2BagOfOptPtr allP)
      (bagAdd (v2BagOfOptPtr cnList) Rown))))) (fun q => by simp only [bagAdd]; omega) hPreF
  refine ⟨indName, _, by
      have hm := hPreF'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm,
    ⟨lparams, _, by
      have hm := hPreF'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm,
    ⟨origTy, _, by
      have hm := hPreF'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm, ?_⟩⟩⟩
  refine ⟨_, v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hPreF'
    (liveNameIn_mono_on hLeCF (heapClosed_reach HC _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndRC)
      hIndC)
    (liveLpsIn_mono_on hLeCF (heapClosed_reach HC _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsRC)
      hLpsC)
    (liveExprIn_mono_on hLeCF (heapClosed_reach HC _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hOrigRC)
      hOrigC)
    fun cval HG mG hLeFG hcval hPreG => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hcv0 : cval = 0#64
  · rw [ite_eq_left hcv0]
    have hPreG' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr allP)
      (bagAdd (v2BagOfOptPtr cnList) Rown)) (fun q => by
        simp only [hcv0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega) hPreG
    refine ⟨_, v2_pos_dec_extra_step hDec hall0 hPreG' fun _ _ mG1 _ hPreG1 => ?_, fun _ _ h => h⟩
    exact ⟨_, v2_pos_dec_extra_step hDec hCnNe hPreG1 fun _ _ mG2 _ _ =>
      hErrQ 15#32 mG2 (by decide), fun _ _ h => h⟩
  · rw [ite_eq_right hcv0]
    have hLeCG : LkHeapLeOn (HeapReach HC (rcSupp RkeepE)) HC HG :=
      LkHeapLeOn.trans (hLeCF.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (hLeFG.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach HC _)
            (hLeCF.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hAllLG := liveLpsIn_mono_on hLeFG (heapClosed_reach HF _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hall0]
      simp only [bagSingle, ↓reduceIte]; omega))
      (liveLpsIn_mono_on hLeCF (heapClosed_reach HC _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hall0]
        simp only [bagSingle, ↓reduceIte]; omega)) hAllLC)
    have hCnLG := liveLpsIn_mono_on hLeFG (heapClosed_reach HF _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCnNe]
      simp only [bagSingle, ↓reduceIte]; omega))
      (liveLpsIn_mono_on hLeCF (heapClosed_reach HC _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCnNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hCnLC)
    have hmG := hPreG.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨isRec', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG,
      ⟨isImp', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG,
      ⟨isK', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG,
      ⟨hasPrj', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG,
      ⟨hasEta', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG,
      ⟨hasLE', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG,
      ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG, ?_⟩⟩⟩⟩⟩⟩⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bnp mx => bnp = lkBox nparams ∧ mx = mG)
      hBox ⟨rfl, rfl⟩) fun bnp mx ⟨hbnp, hmx⟩ => ?_
    cases hbnp; cases hmx
    refine ⟨nindices, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; fperm hmG, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bni mx => bni = lkBox nindices ∧ mx = mG)
      hBox ⟨rfl, rfl⟩) fun bni mx ⟨hbni, hmx⟩ => ?_
    cases hbni; cases hmx
    have hInvIv : v2HeapInv HG (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rall0 cval)
        (lkBox nparams)) (lkBox nindices)) allP) cnList) := by
      have h1 := v2_di_add_box_scalar nindices (v2_di_add_box_scalar nparams
        hPreG.2.2.2.2.2.2.2.2.1)
      have hEq : rcAdd1 (rcAdd1 (bagAdd td3.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cval) (bagAdd (v2BagOfOptPtr allP)
            (bagAdd (v2BagOfOptPtr cnList) Rown)))))) (lkBox nparams)) (lkBox nindices) =
          rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rall0 cval) (lkBox nparams)) (lkBox nindices))
            allP) cnList := by
        funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hcv0, ite_eq_right hall0, ite_eq_right hCnNe]; simp only [bagSingle]
        split <;> split <;> split <;> split <;> split <;> omega
      exact hEq ▸ h1
    refine v2Obs_call1_of_has hIvMk ⟨HG, ext3, Rall0, ⟨lkIt.name, lps, lkIt.type⟩,
      nparams.toNat, nindices.toNat, [lkIt.name], cnNms,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te HG ext3 ed3 td3 (Ffull 0#64 added0),
      hInvIv, hPreG.2.2.2.2.2.2.2.2.2.2.1, hcval hcv0, v2_di_liveNat_lkBox nparams (by omega),
      v2_di_liveNat_lkBox nindices (by omega), hAllLG, hCnLG, hmG,
      fun iv0 HH mH hLeGH hInvH hIv0L hmH => ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun b0 mx => b0 = lkBox 0#64 ∧ mx = mH) hBox
      ⟨rfl, rfl⟩) fun b0 mx ⟨hb0, hmx⟩ => ?_
    cases hb0; cases hmx
    have hInvFin : v2HeapInv HH (bagAdd (v2BagOfOptPtr iv0) (rcAdd1 Rall0 (lkBox 0#64))) := by
      have h1 := v2_di_add_box_scalar 0#64 hInvH
      by_cases h0 : iv0 = 0#64
      · rw [ite_eq_left h0] at h1
        have hEq : rcAdd1 Rall0 (lkBox 0#64) =
            bagAdd (v2BagOfOptPtr iv0) (rcAdd1 Rall0 (lkBox 0#64)) := by
          funext q; simp only [h0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hEq ▸ h1
      · rw [ite_eq_right h0] at h1
        have hEq : rcAdd1 (rcAdd1 Rall0 iv0) (lkBox 0#64) =
            bagAdd (v2BagOfOptPtr iv0) (rcAdd1 Rall0 (lkBox 0#64)) := by
          funext q; simp only [rcAdd1, v2BagOfOptPtr, ite_eq_right h0, bagAdd, bagSingle]
          split <;> split <;> omega
        exact hEq ▸ h1
    have hFrH : LkExtFramed ext3
        (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te HH ext3 ed3 td3 (Ffull 0#64 added0)) :=
      fun q c hq mx hmx => hPreG.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HH) (HB := HG))
          (by unfold v2IndTcSliceMem at hmx; fperm hmx)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HH) (HB := HG)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2)
    have hmH' : (LkTwoZoneExtInv rt HH LkPersistMap.empty ext3 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te HH ext3 ed3 td3
          (Ffull 0#64 added0)) mH := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HG) (HB := HH))
        (by unfold v2IndTcSliceMem at hmH; fperm hmH)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HG) (HB := HH)) (by fperm h1)
      unfold v2IndTcSliceMem; fperm h2
    refine v2Obs_call1_of_has hIvFin ⟨HH, ext3, Rall0, 0,
      ⟨⟨lkIt.name, lps, lkIt.type⟩, nparams.toNat, nindices.toNat, [lkIt.name], cnNms, 0,
        false, false, false, false, false, false, false, false⟩, _,
      by by_cases h0 : iv0 = 0#64
         · exact Or.inl h0
         · exact Or.inr ⟨(hIv0L h0).1, (hIv0L h0).2⟩,
      hInvFin, hFrH, v2_di_liveNat_lkBox 0#64 (by decide), hmH',
      fun iv1 HI mI hLeHI hInvI hIv1L hmI => ?_⟩
    dsimp only
    by_cases hiv1 : iv1 = 0#64
    · rw [ite_eq_left hiv1]; exact hErrQ 15#32 mI (by decide)
    · rw [ite_eq_right hiv1]; rw [ite_eq_right hiv1] at hInvI
      obtain ⟨iv', _, hIv'L⟩ := hIv1L hiv1
      have hFrI : LkExtFramed ext3
          (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te HI ext3 ed3 td3 (Ffull 0#64 added0)) :=
        fun q c hq mx hmx => hFrH q c hq mx (by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HI) (HB := HH))
            (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HI) (HB := HH)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2)
      have hmI' : (LkTwoZoneExtInv rt HI LkPersistMap.empty ext3 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te HI ext3 ed3 td3
            (Ffull 0#64 added0)) mI :=
        by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HH) (HB := HI))
          (by unfold v2IndTcSliceMem at hmI; fperm hmI)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HH) (HB := HI)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2
      refine v2Obs_call1_of_has hCiInd ⟨HI, ext3, Rall0, iv', _, hInvI, hFrI, hIv'L, hmI',
        fun ici HJ mJ hLeIJ hInvJ hIciL hmJ => ?_⟩
      dsimp only
      by_cases hici0 : ici = 0#64
      · rw [ite_eq_left hici0]; exact hErrQ 15#32 mJ (by decide)
      · rw [ite_eq_right hici0]; rw [ite_eq_right hici0] at hInvJ
        have hLeGJ : LkHeapLeOn (HeapReach HG (rcSupp Rall0)) HG HJ :=
          LkHeapLeOn.trans hLeGH (LkHeapLeOn.trans
            (hLeHI.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach HG _) hLeGH
              (fun _ hq => TwoZoneReach.root hq) p hp)
            (hLeIJ.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach HG _)
              (LkHeapLeOn.trans hLeGH (hLeHI.anti fun p' hp' =>
                heapReach_mono_leOn_sub (heapClosed_reach HG _) hLeGH
                  (fun _ hq => TwoZoneReach.root hq) p' hp'))
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLeCJ : LkHeapLeOn (HeapReach HC (rcSupp RkeepE)) HC HJ :=
          LkHeapLeOn.trans hLeCG (hLeGJ.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCG
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hInvJ' : v2HeapInv HJ (bagAdd td3.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ici) Rown)))) := by
          have hEq : rcAdd1 Rall0 ici = bagAdd td3.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr ici) Rown))) := by
            funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr,
              ite_eq_right hici0, bagSingle]; split <;> omega
          exact hEq ▸ hInvJ
        have hmJ' : (LkTwoZoneExtInv rt HJ LkPersistMap.empty ext3 ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw lh ln te HG ext3 ed3 td3
              (Ffull 0#64 added0)) mJ := by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HI) (HB := HG))
            (by unfold v2IndTcSliceMem at hmJ; fperm hmJ)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HI) (HB := HG)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2
        have hPreJ := v2_cc_tcPre_of_baseStep (restBase := Rown) hPreG hLeGJ hInvJ' hmJ'
        have hAlJ := v2Obs_al_of_tcPre hPreC hPreJ
          (hLeCJ.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hAlC
        have hSlotJ := v2Obs_envSlotsMatch_mono (R := Rkeep) hPreC.2.2.2.1 hInvJ'.1.1 hLeCJ hSlotC
        refine ⟨indName, _, by
            have hm := hPreJ.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
            fperm hm, ?_⟩
        have hFJEq : ∀ naV addV,
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆
              cell64 (st + 216#64) nindices ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
              cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
              cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
              cell (t := i32) (st + 160#64) isRec' ⋆ F) =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
              (cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆
                cell64 (st + 216#64) nindices ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
                cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
                cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
                cell (t := i32) (st + 160#64) isRec' ⋆ F)) := fun _ _ => by
          funext mx; apply propext; constructor <;> intro h <;> fperm h
        refine v2LiveCore_addConst_qi_step (pool := pool) (nAdd := 0#64) deps api hL2Sub ro hL1Le
          hB128 hAddSpec haddL (by decide) (fun _ h => by cases h) (hIciL hici0) hici0
          (hFJEq 0#64 added0 ▸ hPreJ) hAlJ hSlotJ
          (fun rc _ _ _ _ hrc hPreK =>
            ⟨_, v2_pos_dec_extra_step hDec hici0 hPreK fun _ _ mL _ _ =>
              by rw [ite_eq_left hrc]; exact hErrQ rc mL hrc, fun _ _ h => h⟩)
          fun HK extK edK mK hSubJK hQiK hTlK hPreK hAlK hSlotK => ?_
        refine ⟨_, v2_pos_dec_extra_step hDec hici0 hPreK fun _ HL mL hLeKL hPreL => ?_,
          fun _ _ h => h⟩
        rw [ite_eq_right (by decide : ¬ (0#32 ≠ 0#32))]
        have hPreL' := (hFJEq (0#64 + 1#64) (added0.set (0#64).toNat indName)).symm ▸ hPreL
        have hLeCL_k : LkHeapLeOn (HeapReach HC (rcSupp Rkeep)) HC HL :=
          LkHeapLeOn.trans (hLeCJ.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega)
            (LkHeapLeOn.trans (hSubJK.anti fun _ _ => trivial)
              (hLeKL.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach HC _)
                  (LkHeapLeOn.trans (hLeCJ.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega)
                    (hSubJK.anti fun _ _ => trivial))
                  (fun _ hq => TwoZoneReach.root hq) p hp)))
        have hAlL := v2Obs_al_of_tcPre hPreK hPreL
          (hLeKL.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hAlK
        have hSlotL := v2Obs_envSlotsMatch_mono (R := Rkeep) hPreK.2.2.2.1
          hPreL.2.2.2.2.2.2.2.2.1.1.1
          (hLeKL.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hSlotK
        exact hOkTail iv' HL extK edK mL hQiK hTlK hLeCL_k hPreL' hAlL hSlotL

/-! ## 3. Public Stage-4 `v2LiveCore_stage4_qiBit_of_canon` -/

public section

/-- **Compiled Stage-4 (`lk_v2_ind_declare_ind_ctors`) `quot_init`/`trust_level` Preservation
(`v2LiveCore_stage4_qiBit_of_canon`):**
proves directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` starting from
`V2IndObsWireSt3` + Stage-3 `v2ObsEnvMetaMatch ed3 lkenv` that whenever
`lk_v2_ind_declare_ind_ctors` returns `0#32`, `v2ObsEnvMetaMatch ed4 lkenv` holds on `ed4`! -/
theorem v2LiveCore_stage4_qiBit_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool} {m3 : Mem 64}
    (hSt3 : V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3)
    (hMeta3 : ∀ envRaw H3 ext3 ed3 R_c R_e,
      (cell64 (st + 16#64) envRaw ⋆ R_c) m3 →
      sfSafeEnvInv (H3, ext3) envRaw ed3 →
      (ed3.mem (H3, ext3) envRaw ⋆ R_e) m3 →
      v2ObsEnvMetaMatch ed3 lkenv) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_declare_ind_ctors" [i64] [i32]
      (st, ()) m3
      (fun r m4 => r.1 = 0#32 →
        ∀ envRaw H4 ext4 ed4 R_c R_e,
          (cell64 (st + 16#64) envRaw ⋆ R_c) m4 →
          sfSafeEnvInv (H4, ext4) envRaw ed4 →
          (ed4.mem (H4, ext4) envRaw ⋆ R_e) m4 →
          v2ObsEnvMetaMatch ed4 lkenv)
      (fun _ _ _ _ => False) := by
  have hCal := v2Obs_stage4Callees_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
  have hCal' := hCal
  rcases hCal' with ⟨_, _, hSpec, _, hInc, hDec, _, _, _, _, _, hNil, hCons, _, _, _, _, _,
    _, _, _, _⟩
  refine hSpec (st, ()) m3 _ _ ?_
  obtain ⟨hSt3Raw, _, _, _, _, _, hWire3⟩ := hSt3
  rcases hSt3Raw with ⟨_, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors,
    nctors, h⟩
  rcases h with ⟨ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', h⟩
  rcases h with ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta', h⟩
  rcases h with ⟨seen', added0, idx0, min0, H3, ext3, envData3, td3, lctxN', pfxNm, uRes, rest,
    F, h⟩
  rcases h with ⟨_, _, _, hnpLe, _, hncEq, hncLe, _, hniLe, _, h⟩
  rcases h with ⟨_, hseenL, hadded0L, _, _, _, hArOk, hSeen3, h⟩
  rcases h with ⟨hLps3, hLpsR3, _, _, hIndNm3, hIndNmR3, hOrig3, hOrigR3, hCtors3, hCtorsR3, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h⟩
  rcases h with ⟨_, _, hPre3, hAl3, _⟩
  have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
  have hLh3 : LkLiveHeapInv rt H3 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hPre3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨hSlot3, _, _, _, _, _, _, _⟩ :=
    hWire3 envRaw stRaw lh' H3 ext3 envData3 td3 lctxN' _ _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm3; fperm hm3)
      hLh3 hPre3.2.2.2.1 hPre3.2.2.2.2.2.2.2.1
      (by unfold v2IndTcSliceMem at hm3; fperm hm3) (by unfold v2IndTcSliceMem at hm3; fperm hm3)
  have hMeta3' : v2ObsEnvMetaMatch envData3 lkenv :=
    hMeta3 envRaw H3 ext3 envData3 _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3) hPre3.2.2.2.1
      (by unfold v2IndTcSliceMem at hm3; fperm hm3)
  let Rown := bagAdd (v2BagOfOptPtr elimLvl')
    (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)
  let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
  let RkeepE := bagAdd envData3.bag Rkeep
  let Rall0 := bagAdd td3.bag RkeepE
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 96#64) lv' ⋆ cell64 (st + 104#64) ic' ⋆
    cell64 (st + 112#64) rl' ⋆ cell64 (st + 120#64) elimLvl' ⋆ cell64 (st + 128#64) rn' ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 2096#64) ta' ⋆ v2ObsRecScratchMem st F
  let Fhdr (naV : BitVec 64) (addV : List (BitVec 64)) :=
    cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
    cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
    cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ Ftail
  have hF3Eq : v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
      (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
        (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
         cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
         cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
         cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
         cell (t := i32) (st + 160#64) isRec' ⋆
         v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen' F)) =
      (array64 (st + 1584#64) seen' ⋆ Fhdr 0#64 added0) := by
    funext mx; apply propext
    unfold v2IndPosExtraMem v2CtExtraMem v2ObsStage36TailMem; dsimp only [Fhdr, Ftail]
    constructor <;> intro h <;> fperm h
  have hPre3F := hF3Eq ▸ hPre3
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm3
  unfold v2IndDeclareIndCtorsSpec; dsimp only
  refine ⟨rt, _, by
      have hm := hPre3F.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm,
    ⟨indName, _, by
      have hm := hPre3F.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      dsimp only [Fhdr] at hm; fperm hm, ?_⟩⟩
  have hIndNmRa : HeapReach H3 (rcSupp Rall0) indName :=
    heapReach_mono_roots (fun q hq => by
      simp only [Rall0, RkeepE, Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR3
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPre3F (v2_liveName_liveObj hIndNm3)
    (Or.inr (Or.inr hIndNmRa)) fun mA hLe3A hPreA => ?_, fun _ _ h => h⟩
  let HA := H3.incAtN indName 1
  refine ⟨indName, _, by
      have hm := hPreA.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      dsimp only [Fhdr] at hm; fperm hm, ?_⟩
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun nil0 mx => nil0 = 1#64 ∧ mx = mA) hNil
    ⟨rfl, rfl⟩) fun nil0 mx ⟨hnil, hmx⟩ => ?_
  cases hnil; cases hmx
  have hInvAll : v2HeapInv HA (rcAdd1 (rcAdd1 Rall0 indName) 1#64) := by
    have h1 := v2HeapInv_add_scalar hPreA.2.2.2.2.2.2.2.2.1 (Or.inr (by decide :
        isTaggedScalar 1#64 = true))
    have hEq : rcAdd1 (rcAdd1 Rall0 indName) 1#64 =
        rcAdd1 (bagAdd td3.bag (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr indName) Rown)))) 1#64 := by
      funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hIndNmNe]; simp only [bagSingle]; split <;> split <;> omega
    exact hEq ▸ h1
  refine v2Obs_call1_of_has hCons ⟨HA, ext3, Rall0, lkIt.name, [],
    v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HA ext3 envData3 td3
      (array64 (st + 1584#64) seen' ⋆ Fhdr 0#64 added0),
    hInvAll, hPreA.2.2.2.2.2.2.2.2.2.2.1,
    liveNameIn_mono_on hLe3A (heapClosed_reach H3 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR3)
      hIndNm3,
    rfl, hPreA.2.2.2.2.2.2.2.2.2.2.2, fun allP HB mB hLeAB hInvB hAllL hmB => ?_⟩
  dsimp only
  by_cases hall0 : allP = 0#64
  · rw [ite_eq_left hall0]; exact fun h0 => absurd h0 (by decide)
  · rw [ite_eq_right hall0]; rw [ite_eq_right hall0] at hInvB
    have hLe3B : LkHeapLeOn (HeapReach H3 (rcSupp RkeepE)) H3 HB :=
      LkHeapLeOn.trans (hLe3A.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [RkeepE, Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
        (hLeAB.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rall0, RkeepE, Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H3 _)
            (hLe3A.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [RkeepE, Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun cn0 mx => cn0 = 1#64 ∧ mx = mB) hNil
      ⟨rfl, rfl⟩) fun cn0 mx ⟨hcn0, hmx⟩ => ?_
    cases hcn0; cases hmx
    have hInvB1 : v2HeapInv HB (bagAdd td3.bag (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr allP) Rown))))) := by
      have h1 := v2HeapInv_add_scalar hInvB (Or.inr (by decide : isTaggedScalar 1#64 = true))
      have hEq : rcAdd1 (rcAdd1 Rall0 allP) 1#64 = bagAdd td3.bag (bagAdd envData3.bag
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr allP) Rown)))) := by
        funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hall0, ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
        simp only [bagSingle]; split <;> split <;> omega
      exact hEq ▸ h1
    have hPreB := v2_cc_tcPre_of_baseStep (restBase := Rown) hPreA
      (hLeAB.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall0, RkeepE, Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega) hInvB1 hmB
    have hmB' := hPreB.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨nctors, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem at hmB'
        dsimp only [Fhdr, Ftail] at hmB'; fperm hmB',
      ?_⟩
    have hLe3B_k : LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 HB :=
      hLe3B.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega
    refine ⟨nctors.toNat, s4q_buildCnList_walk (nLim := lkIt.ctors.length) hInc hDec hCons hall0
      hseenL hncLe (fun j hj hjl => by
        obtain ⟨hL, hR⟩ := hSeen3 j hj hjl
        have hR' : HeapReach H3 (rcSupp Rkeep) (seen'[j]'hjl) := hR
        exact ⟨(lkIt.ctors[j]'hj).name, liveNameIn_mono_on hLe3B_k (heapClosed_reach H3 _) hR' hL,
          heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3B_k
            (fun _ hq => TwoZoneReach.root hq) _ hR'⟩)
      (fun _ h0 => absurd h0 (by decide)) nctors.toNat nctors 1#64 [] HB mB (Nat.le_refl _)
      (by omega) (LkHeapLeOn.refl _ HB) rfl hPreB
      fun cnList cnNms HC mC hLeBC hCnLC hPreC => ?_⟩
    have hLe3C : LkHeapLeOn (HeapReach H3 (rcSupp RkeepE)) H3 HC :=
      LkHeapLeOn.trans hLe3B (hLeBC.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3B
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe3C_k : LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 HC :=
      hLe3C.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega
    have hPreC' : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HC ext3 envData3 td3 lctxN'
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown))
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) 0#64 ⋆ array64 (st + 1040#64) added0 ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
          cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
          cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
          (array64 (st + 1584#64) seen' ⋆ Ftail)) mC := by
      have hBag : bagAdd (v2BagOfOptPtr cnList) (bagAdd (v2BagOfOptPtr allP) Rown) =
          bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown) := by
        funext q; simp only [bagAdd]; omega
      have hFEq : (array64 (st + 1584#64) seen' ⋆ Fhdr 0#64 added0) =
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) 0#64 ⋆ array64 (st + 1040#64) added0 ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
            cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆
            cell64 (st + 216#64) nindices ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
            cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
            cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
            cell (t := i32) (st + 160#64) isRec' ⋆ (array64 (st + 1584#64) seen' ⋆ Ftail)) := by
        funext mx; apply propext; dsimp only [Fhdr]; constructor <;> intro h <;> fperm h
      exact hFEq ▸ hBag ▸ hPreC
    have hAlC := v2Obs_al_of_tcPre hPre3F hPreC'
      (hLe3C.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hAl3
    have hSlotC := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre3F.2.2.2.1
      hPreC'.2.2.2.2.2.2.2.2.1.1.1 hLe3C hSlot3
    have hAllLC := liveLpsIn_mono_on hLeBC (heapClosed_reach HB _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hall0]
      simp only [bagSingle, ↓reduceIte]; omega)) (hAllL hall0)
    refine s4q_declIndTail_walk deps api hL2Sub ro hL1Le hB128 hCal hnpLe hniLe hadded0L hall0
      (liveLpsIn_mono_on hLe3C_k (heapClosed_reach H3 _) hLpsR3 hLps3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k (fun _ hq => TwoZoneReach.root hq)
        lparams hLpsR3)
      (liveNameIn_mono_on hLe3C_k (heapClosed_reach H3 _) hIndNmR3 hIndNm3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k (fun _ hq => TwoZoneReach.root hq)
        indName hIndNmR3)
      (liveExprIn_mono_on hLe3C_k (heapClosed_reach H3 _) hOrigR3 hOrig3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k (fun _ hq => TwoZoneReach.root hq)
        origTy hOrigR3)
      hAllLC hCnLC hPreC' hAlC hSlotC (fun _ _ hrc h0 => absurd h0 hrc)
      fun iv' HL extL edL mL hQiL hTlL hLeCL hPreL hAlL hSlotL => ?_
    have hmL := hPreL.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨ctors, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem at hmL; dsimp only [Ftail] at hmL; fperm hmL,
      ⟨lkIt.ctors.length, ?_⟩⟩
    have hLe3L_k : LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 HL :=
      LkHeapLeOn.trans hLe3C_k (hLeCL.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k (fun _ hq => TwoZoneReach.root hq)
          p hp)
    have hPreL' : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HL extL edL td3 lctxN' Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
          array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          (cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
            cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
            cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
            cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
            (array64 (st + 1584#64) seen' ⋆ Ftail))) mL := by
      have hEq : (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
          array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
          cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
          cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
          (array64 (st + 1584#64) seen' ⋆ Ftail)) =
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
            array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
            cell64 (st + 64#64) indName ⋆
            (cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
              cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
              cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
              cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
              (array64 (st + 1584#64) seen' ⋆ Ftail))) := by
        funext mx; apply propext; constructor <;> intro h <;> fperm h
      exact hEq ▸ hPreL
    exact s4q_declCtorsLoop_walk deps api hL2Sub ro hL1Le hB128 hCal hnpLe hArOk hLps3 hLpsR3
      hIndNm3 hIndNmR3 lkIt.ctors ctors 0#64 (0#64 + 1#64) (added0.set (0#64).toNat indName)
      HL extL edL (lkenv.setConst (.inductInfo iv')) mL hncLe (by simp; omega) (by simp [hadded0L])
      (by simp; omega) (fun _ h => h) hLe3L_k
      (v2Obs_listRealizes_monoOn_s1 (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
        hLe3L_k (heapClosed_reach H3 _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe3L_k (heapClosed_reach H3 _) hq)
        hCtorsR3 hCtors3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3L_k (fun _ hq => TwoZoneReach.root hq)
        ctors hCtorsR3)
      ⟨by rw [hQiL]; exact hMeta3'.1, by rw [hTlL]; exact hMeta3'.2⟩
      hAlL hSlotL hPreL'

end

#assert_std3 v2LiveCore_envMeta_of_cells
#assert_std3 v2LiveCore_addConst_qi_step
#assert_std3 v2LiveCore_stage4_qiBit_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage4Qi
