/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage4Qi
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Main
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs `SfEnvLiveCore` Closure — Stage-3 & Stage-4 `quot_init`/`trust_level` Preservation
  (`SingleFile/UnivV2IndObsLiveCoreStage3Qi`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2LiveCore_envErase_qiBit_of_canon`**:
   conjoins `v2ObsWire_envErase_of_canon` with `v2LiveCore_envErase_qiBit_canon` on real compiled
   `sfV2IndCanonPreEnv`, proving `V2IndObsEnvTableAligned`, `v2ObsEnvSlotsMatch`,
   `envData'.ver = envData.ver + 1#64`, `(envData'.qi &&& 1#32) = (envData.qi &&& 1#32)`, AND
   `envData'.tl = envData.tl`.
2. **`v2LiveCore_stage3_qiBit_of_canon`**:
   proves on real compiled `sfV2IndCanonPreEnv` starting from `V2IndObsWireSt2` that compiled
   Stage 3 (`lk_v2_ind_check_ctors`) preserves `v2ObsEnvMetaMatch ed3 lkenv` on `r.1 = 0#32`.
3. **`v2LiveCore_stage4_qiBit_of_canon`**:
   proves on real compiled `sfV2IndCanonPreEnv` starting from `V2IndObsWireSt3` +
   `v2ObsEnvMetaMatch ed3 lkenv` that compiled Stage 4 (`lk_v2_ind_declare_ind_ctors`) preserves
   `v2ObsEnvMetaMatch ed4 lkenv` on `r.1 = 0#32`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCoreStage3Qi leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage3Qi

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
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafeL1 UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeDeclInd
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage3Main UnivV2IndObsStage4
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFieldBridgeBase UnivV2IndObsWireBase UnivV2IndObsWireEnv
open UnivV2SoundStepLeafCloseInd (v2Obs_posHelperCallees_of_canon)
open UnivV2IndObsLiveCoreClean UnivV2IndObsLiveCoreStage4Qi
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Public `v2LiveCore_envErase_qiBit_of_canon` -/

public section

/-- **Compiled `quot_init`-Bit & `trust_level`-Preserving `lk_env_erase`
(`v2LiveCore_envErase_qiBit_of_canon`):**
conjoins `v2ObsWire_envErase_of_canon` with `v2LiveCore_envErase_qiBit_canon` on real compiled
`sfV2IndCanonPreEnv`, returning `V2IndObsEnvTableAligned`, `v2ObsEnvSlotsMatch`,
`envData'.ver = envData.ver + 1#64`, `(envData'.qi &&& 1#32) = (envData.qi &&& 1#32)`, AND
`envData'.tl = envData.tl`! -/
theorem v2LiveCore_envErase_qiBit_of_canon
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
    {rt pool envRaw nmPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {nm : LkName} {ci : LkConstInfo} {envData : LkDecodeEnvData} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCiNm : ci.name = nm) (hAbs : lkenv.find? nm = none)
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hAr : v2EnvRecArityOk (H, ext) envData)
    (hNm : LiveNameIn H nmPtr nm) (hNmR : HeapReach H (rcSupp R) nmPtr)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hFr : LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData (lkenv.setConst ci))
    (hMatch : v2ObsEnvSlotsMatch H envData (lkenv.setConst ci)) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_env_erase" [i64, i64, i64, i64] i32 (rt, pool, envRaw, nmPtr, ())
      (fun _ m' => ∃ H' envData',
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        envData'.es = envData.es ∧ envData'.ver = envData.ver + 1#64 ∧
        sfSafeEnvInv (H', ext) envRaw envData' ∧ v2EnvRecArityOk (H', ext) envData' ∧
        v2HeapInv H' (bagAdd envData'.bag R) ∧
        LkExtFramed ext (envData'.mem (H', ext) envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData'.mem (H', ext) envRaw ⋆ F) m' ∧
        V2IndObsEnvTableAligned m' envData' lkenv ∧
        v2ObsEnvSlotsMatch H' envData' lkenv ∧
        (envData'.qi &&& 1#32) = (envData.qi &&& 1#32) ∧
        envData'.tl = envData.tl) m := by
  have hConj : v2ObsEnvConj (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have h1 := v2ObsWire_envErase_of_canon (pool := pool) deps api hL2Sub ro hL1Le hB128 hCiNm hAbs
    hEnv hAr hNm hNmR hInv hFr hm hAl hMatch
  have h2 := v2LiveCore_envErase_qiBit_canon (pool := pool) deps api hL2Sub ro hL1Le hB128 hCiNm
    hEnv hNm hNmR hInv hFr hm hAl
  refine v2Call1_mono (v2Obs_call1_conj hConj h1 h2) fun _ m' ⟨hA, hB⟩ => ?_
  rcases hA with ⟨H', d', hLe, hEs, hVer, hEnv', hAr', hInv', hFr', hm', hAl', hMatch'⟩
  rcases hB with ⟨qi', R', hQiBit, hmQi⟩
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) d'.qi ⋆
      cell (t := i32) (envRaw + 36#64) d'.tl ⋆ RF) m' := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp (by fperm hm' :
      (d'.mem (H', ext) envRaw ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F)) m')
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : d'.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv'.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hmEd⟩ := hEdCells
  have hEq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {G1 G2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ G1) m' → (cell (t := i32) a v2 ⋆ G2) m' → v1 = v2 :=
    fun ha hb => v2Obs_cell_eq_of_sep (t := i32) ha hb (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  have hQiEq : d'.qi = qi' := hEq32 (by fperm hmEd) (by fperm hmQi)
  have hTlEq : d'.tl = envData.tl := hEq32 (by fperm hmEd) (by fperm hmQi)
  exact ⟨H', d', hLe, hEs, hVer, hEnv', hAr', hInv', hFr', hm', hAl', hMatch',
    hQiEq ▸ hQiBit, hTlEq⟩

end

/-! ## 2. Private Helpers for Stage-3 `qiBit` + `tl` Preservation -/

private theorem lcq_bagOfArrPrefix_pos {arr : List (BitVec 64)} {n i : Nat}
    (hi : i < n) (hil : i < arr.length) (hne : arr[i]'hil ≠ 0#64) :
    0 < v2BagOfArrPrefix n arr (arr[i]'hil) := by
  induction n generalizing arr i with
  | zero => omega
  | succ n ih =>
    cases arr with
    | nil => simp at hil
    | cons a tl =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hne ⊢
        simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
        omega
      | succ i' =>
        simp only [List.getElem_cons_succ] at hne ⊢
        simp only [v2BagOfArrPrefix, bagAdd]
        have := ih (arr := tl) (i := i') (by omega) (by simp at hil; omega) hne
        omega

private theorem lcq_mkPre8 {st rt pool envRaw stRaw lh' ln' nparams indName ic' ngPfx ngIdx'
    nindices lparams origTy ctors rl' rn' aci : BitVec 64}
    {tmpErr' isImp' hasPrj' hasLE' : BitVec 32}
    {par' ta seen0 lctxN' : List (BitVec 64)}
    {H6 H7 H8 : LkHeapMap} {ext1 ext7 : AllocMap} {envData envData7 : LkDecodeEnvData}
    {td1 : LkDecodeTcStateData} {Rrest : Bag} {Fcc : Mem 64 → Prop} {m6 m8 : Mem 64}
    (hPre6 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H6 ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m6)
    (hExtKeep7 : ∀ q c, (∀ mF, (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) mF →
      q ∈ mF) → ext1 q = some c → ext7 q = some c)
    (hExtNew7 : ∀ q c, ext7 q = some c →
      (envData7.es ≠ 0#64 ∧ q = envData7.es) ∨
      ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext1 q = some c))
    (hEnv7 : sfSafeEnvInv (H7, ext7) envRaw envData7)
    (hAr7 : v2EnvRecArityOk (H7, ext7) envData7)
    (hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H6 H8)
    (hle78 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd envData7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) H7 H8)
    (hInv8 : v2HeapInv H8 (bagAdd td1.bag (bagAdd envData7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))
    (hm8 : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆ envData7.mem (H7, ext7) envRaw ⋆
      td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) m8) :
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 envData7 td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m8 := by
  have hSp8 : v2ExtFramedSplit ext7 0#64 stRaw envRaw envData7 td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) := by
    intro q c hq
    rcases hExtNew7 q c hq with ⟨hes7, rfl⟩ | ⟨hne0, hq1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes7, rfl⟩)))
    · rcases hPre6.2.2.2.2.2.2.2.2.2.1 q c hq1 with h | h | h | ⟨h0, rfl⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd rfl (hne0 h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hEnv8 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv7
    (lkDecodePreservesOn_of_heapLeOn (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h) hInv8.1.1
  have hAr8 := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv7 hAr7 hInv8.1.1
    (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
  have hTc8 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe68.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h)
  have hLctx8 : LiveLctxChainMemSafe H8 lctxN' lh' := by
    cases hPre6.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on hLe68 (heapClosed_reach H6 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
        simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
  have hm8Tc : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 envData7 td1
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) m8 := by
    have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H7) (HB := H8))
      (by fperm hm8 : (envData7.mem (H7, ext7) envRaw ⋆ _) m8)
    have h2 := sep_mono (fun _ => v2_tc_mem_mono_ext (HB := H8) (extB := ext7)
      (fun q c hmem hq => hExtKeep7 q c (fun mx hmx =>
        sep_mem_of_left (by fperm hmx) fun _ => hmem _) hq))
      (by fperm h1 : (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆ _) m8)
    unfold v2IndTcSliceMem; fperm h2
  exact ⟨hPre6.1, hPre6.2.1, hPre6.2.2.1, hEnv8, hTc8, hAr8, hPre6.2.2.2.2.2.2.1, hLctx8, hInv8,
    hSp8, fun q c hq mx hmx => v2ExtFramed_of_split (H := H8) (rt := rt) (pool := pool) hSp8 q c hq
      mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm8Tc⟩

private theorem lcq_dupLoop_walk {Γc : Env} {st rt pool envRaw stRaw lh ln seen_n cnm : BitVec 64}
    {te : BitVec 32} {seen : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {Rown : Bag}
    {cNm : LkName} {F : Mem 64 → Prop} {m : Mem 64} {onDone : BitVec 32 → Mem 64 → Prop}
    (hNEq : Γc.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec)
    (hSeenL : seen.length = 64) (hSnLe : seen_n.toNat ≤ 64)
    (hSeenLive : ∀ j (_hj : j < seen_n.toNat) (hl : j < seen.length),
      ∃ nm, LiveNameIn H (seen[j]'hl) nm ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) (seen[j]'hl))
    (hCnm : LiveNameIn H cnm cNm)
    (hCnmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) cnm)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (cell64 (st + 8#64) pool ⋆ array64 (st + 1584#64) seen ⋆ F) m)
    (hDone : ∀ rc, onDone rc m) :
    ∀ (k : Nat) (sj : BitVec 64), seen_n.toNat - sj.toNat ≤ k → sj.toNat ≤ seen_n.toNat →
      v2IndCtorDupLoop Γc st seen_n cnm onDone k sj m := by
  intro k; induction k with
  | zero =>
    intro sj hk hle
    have heq : sj.toNat = seen_n.toNat := by omega
    exact ⟨by simp [BitVec.ult, heq], hDone 0#32⟩
  | succ k ih =>
    intro sj hk hle
    unfold v2IndCtorDupLoop
    by_cases hlt : sj.ult seen_n = true
    · rw [ite_eq_left hlt]
      have hltN : sj.toNat < seen_n.toNat := by simpa [BitVec.ult] using hlt
      have hjl : sj.toNat < seen.length := by omega
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩
      dsimp only
      obtain ⟨Rs, hS1, _⟩ := v2Obs_array64_split_idx seen (st + 1584#64) sj.toNat hjl 0#64
      have hAddr : st + 1584#64 + sj * 8#64 = st + 1584#64 + BitVec.ofNat 64 (sj.toNat * 8) :=
        congrArg (st + 1584#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
      refine ⟨seen[sj.toNat]'hjl,
        LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
          ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
          cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
          Rs ⋆ F,
        by rw [hAddr]; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; rw [hS1] at hm; fperm hm, ?_⟩
      dsimp only
      obtain ⟨nmj, hNmj, hNmjR⟩ := hSeenLive sj.toNat hltN hjl
      refine ⟨_, v2_cc_name_eq_step hNEq hPre hNmj
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hNmjR)
        hCnm (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hCnmR) ?_, fun _ _ h => h⟩
      dsimp only
      by_cases heq : nmj = cNm
      · rw [ite_eq_left heq, ite_eq_left (by decide)]; exact hDone 13#32
      · rw [ite_eq_right heq, ite_eq_right (by decide)]
        have hs1 : (sj + 1#64).toNat = sj.toNat + 1 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : sj.toNat + 1 < 2 ^ 64)]
        exact ih (sj + 1#64) (by rw [hs1]; omega) (by rw [hs1]; omega)
    · rw [ite_eq_right hlt]; exact hDone 0#32

private theorem lcq_fieldUniv_walk {Γc : Env}
    {st rt pool envRaw stRaw lh ln ds rl : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rown : Bag} {uRes uDs : LkLevel} {F : Mem 64 → Prop} {m : Mem 64}
    {onOk : Mem 64 → Prop} {onErr : BitVec 32 → Mem 64 → Prop}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hGeq : Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γc.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hDsNe : ds ≠ 0#64) (hDs : LiveExprIn H ds (.sort uDs))
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) rl)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ds) Rown)
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
        cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F) m)
    (hOk : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) Rown))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr ds) Rown)
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
          cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F) m' →
      onOk m')
    (hErr : ∀ rc H' m', rc ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
          cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F) m' →
      onErr rc m') :
    v2IndCtorFieldUniv Γc st rt ds onOk onErr m := by
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCtorFieldUniv
  refine ⟨isImp, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases himp : isImp = 0#32
  · rw [ite_eq_left himp]
    refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm,
      ⟨rl, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩⟩
    rcases hDs with ⟨dsl, hcDs, hDsl⟩
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have ⟨eDsl, _, _, hGetDsl⟩ := v2_ctor_obj_cell64 (rt := rt) hcDs (k := 0) (by simp) (by simp)
    refine v2Obs_call1_of_has hGet (hGetDsl (by decide) m hLh _ _ ?_)
    dsimp only
    have hDslR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) Rown))))) dsl :=
      TwoZoneReach.step (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hDsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) eDsl
    have hRlRa : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) Rown))))) rl :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hRlR
    refine ⟨_, v2_cc_level_is_geq_step hGeq hPre hRl hRlRa hDsl.1 hDslR
      fun geq H1 m1 hLe1 _ hPre1 => ?_, fun _ _ h => h⟩
    have hLe1_e : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) Rown))))) H H1 :=
      hLe1.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    dsimp only
    by_cases hg2 : geq = 2#32
    · rw [ite_eq_left hg2]
      exact ⟨_, v2_pos_dec_extra_step hDec hDsNe hPre1 fun _ H2 m2 hLe12 hPre2 =>
        hErr 15#32 H2 m2 (by decide)
          (LkHeapLeOn.trans (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (hLe12.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _)
                (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) p hp))) hPre2, fun _ _ h => h⟩
    · rw [ite_eq_right hg2]
      by_cases hg0 : geq = 0#32
      · rw [ite_eq_left hg0]
        have hAfterP : ∀ (pok : BitVec 32),
            (if pok = 0#32 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ())
              (fun _ => onErr 13#32) m1 else onOk m1) := fun pok => by
          by_cases hp0 : pok = 0#32
          · rw [ite_eq_left hp0]
            exact ⟨_, v2_pos_dec_extra_step hDec hDsNe hPre1 fun _ H2 m2 hLe12 hPre2 =>
              hErr 13#32 H2 m2 (by decide)
                (LkHeapLeOn.trans (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (hLe12.anti fun p hp => heapReach_mono_roots
                    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H _)
                      (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (fun _ hq => TwoZoneReach.root hq) p hp))) hPre2, fun _ _ h => h⟩
          · rw [ite_eq_right hp0]; exact hOk H1 m1 hLe1_e hPre1
        have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨hasLE, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, ?_⟩
        dsimp only
        by_cases hle0 : hasLE = 0#32
        · rw [ite_eq_left hle0]
          refine ⟨hasPrj, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, ?_⟩
          dsimp only
          by_cases hp0 : hasPrj = 0#32
          · rw [ite_eq_left hp0]
            refine ⟨rl, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, ?_⟩
            dsimp only
            have hRl1 := liveLevelIn_mono_on hLe1 (heapClosed_reach H _) hRlRa hRl
            have hRlR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ds) Rown))))) rl :=
              heapReach_mono_leOn_sub (heapClosed_reach H _) hLe1
                (fun _ hq => TwoZoneReach.root hq) rl hRlRa
            refine ⟨_, v2_cc_level_unary_step hNormZ hPre1 hRl1 hRlR1 fun z0 m2 _ hPre2 => ?_,
              fun _ _ h => h⟩
            dsimp only
            by_cases hz2 : z0 = 2#32
            · rw [ite_eq_left hz2]
              exact ⟨_, v2_pos_dec_extra_step hDec hDsNe hPre2 fun _ H2 m3 hLe23 hPre3 =>
                hErr 15#32 H2 m3 (by decide)
                  (LkHeapLeOn.trans (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (hLe23.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (heapReach_mono_leOn_sub (heapClosed_reach H _)
                        (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega)
                        (fun _ hq => TwoZoneReach.root hq) p hp))) hPre3, fun _ _ h => h⟩
            · rw [ite_eq_right hz2]
              by_cases hz0 : z0 = 0#32
              · rw [ite_eq_left hz0]
                exact ⟨_, v2_pos_dec_extra_step hDec hDsNe hPre2 fun _ H2 m3 hLe23 hPre3 =>
                  hErr 13#32 H2 m3 (by decide)
                    (LkHeapLeOn.trans (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (hLe23.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                        (heapReach_mono_leOn_sub (heapClosed_reach H _)
                          (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega)
                          (fun _ hq => TwoZoneReach.root hq) p hp))) hPre3, fun _ _ h => h⟩
              · rw [ite_eq_right hz0]; exact hOk H1 m2 hLe1_e hPre2
          · rw [ite_eq_right hp0]; exact hAfterP 0#32
        · rw [ite_eq_right hle0]; exact hAfterP 0#32
      · rw [ite_eq_right hg0]; exact hOk H1 m1 hLe1_e hPre1
  · rw [ite_eq_right himp]; exact hOk H m (LkHeapLeOn.refl _ H) hPre

private theorem lcq_teleLoop_paramStep {Γc : Env}
    {st rt pool envRaw stRaw sh ln nparams indName indConst ngPfx ng nindices lparams origTy
      ctors rl rn cur i domP : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN0 : List (BitVec 64)} {H0 H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo} {ngCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {onNext : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxTy : Γc.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γc.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hnpLe : nparams.toNat ≤ 16) (hparL : par.length = 16)
    (htaL : ta.length = 32) (hiLtP : i.toNat < nparams.toNat) (hngLe : ng.toNat ≤ ngCap)
    (hCurNe : cur ≠ 0#64) (hCurL0 : LiveExprIn H cur (.forallE un domE bdE bi))
    (hDomL : LiveExprIn H domP domE) (eDom : TwoZoneEdge H LkPersistMap.empty cur domP)
    (hPar0 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H0 (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H0 lctxN0 fid ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par[j]'hjl))
    (hLctx0 : LiveLctxChainMemSafe H0 lctxN0 sh)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H)
    (hPre : v2IndTcPre st rt pool envRaw stRaw sh ln te H ext ed td lctxN0
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hDone : ∀ (cur' i' lh' ln' ng' : BitVec 64) (rc' te' : BitVec 32)
      (ta' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ng'.toNat ≤ ngCap →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H' →
      (rc' = 0#32 → cur' ≠ 0#64) → (cur' ≠ 0#64 → ∃ curE, LiveExprIn H' cur' curE) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
        (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onDone cur' i' rc' m')
    (hNext : ∀ (nxt : BitVec 64) (te1 : BitVec 32) (H3 : LkHeapMap) (ext1 : AllocMap)
      (td1 : LkDecodeTcStateData) (nxtE : LkExpr) (m3 : Mem 64),
      nxt ≠ 0#64 → LiveExprIn H3 nxt nxtE →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H3 →
      v2IndTcPre st rt pool envRaw stRaw sh ln te1 H3 ext1 ed td1 lctxN0
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3 →
      onNext nxt (i + 1#64) m3) :
    v2Rd64 (st + 272#64 + i * 8#64) (fun pf =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (pf, 0#32, ()) (fun pnm =>
      v2Call1 Γc "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnm, ()) (fun pty =>
      v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, domP, pty, ()) (fun deq m3 =>
        v2Rd32 (st + 164#64) (fun te1 m4 =>
          if te1 ≠ 0#32 then onDone cur i te1 m4
          else if deq = 0#32 then onDone cur i 13#32 m4
          else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd =>
            v2Rd64 (st + 272#64 + i * 8#64) (fun pf2 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pf2, ()) (fun nxt =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                  if nxt = 0#64 then onDone 0#64 i 15#32 m8
                  else onNext nxt (i + 1#64) m8)))) m4) m3)))) m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Rkeep0E := bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
  have hLe0_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H :=
    hLe0.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
  have hLift0 : ∀ (Rbig : Bag), (∀ q, Rkeep0 q ≤ Rbig q) →
      ∀ p, HeapReach H0 (rcSupp Rkeep0) p → HeapReach H (rcSupp Rbig) p := fun _ hR p hp =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hR q; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq => TwoZoneReach.root hq)
        p hp)
  have hShR0 : sh ≠ 1#64 → HeapReach H0 (rcSupp Rkeep0E) sh := fun _ =>
    TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hLctx0).1
      simp only [Rkeep0E, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
      simp only [bagSingle, ↓reduceIte]; omega)
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hjl : i.toNat < par.length := by omega
  obtain ⟨RsP, hSP, _⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hjl 0#64
  have hAddrP : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
    congrArg (st + 272#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
  refine ⟨par[i.toNat]'hjl,
    LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
      ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
      cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) sh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
      cell64 (st + 216#64) nindices ⋆ RsP ⋆ array64 (st + 2096#64) ta ⋆
      v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F,
    by rw [hAddrP]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
       rw [hSP] at hm; fperm hm, ?_⟩
  dsimp only
  obtain ⟨fid, hParL0, hParIn0, hParR0⟩ := hPar0 i.toNat hiLtP hjl
  have hParL := liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hParR0 hParL0
  rcases hParL with ⟨pnmP, hcFv, hPnmL⟩
  have ⟨ePnm, _, _, hGetPnm⟩ :=
    v2_ctor_obj_cell64 (rt := rt) hcFv (k := 0) (by simp) (by simp)
  refine v2Obs_call1_of_has hGet (hGetPnm (by decide) m hLh _ _ ?_)
  have hPnmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) pnmP :=
    TwoZoneReach.step (hLift0 _ (fun q => by simp only [bagAdd]; omega) _ hParR0) ePnm
  refine ⟨_, v2_cc_lctx_get_type_step hLctxTy hPre hPnmL hPnmR
    (v2FvarInLctx_mono hLe0 hLctx0 hShR0 hParIn0) fun pty ptyE hPtyL hPtyR => ?_,
    fun _ _ h => h⟩
  have hDomR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) domP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)) eDom
  refine ⟨_, hDefEq (st, domP, pty, ()) m _ _ ⟨envRaw, stRaw, sh, ln, te, H, ext, ed, td,
    lctxN0, bagAdd (v2BagOfOptPtr cur) Rkeep0, domE, ptyE, _, hPre, hDomL, hDomR, hPtyL,
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPtyR,
    fun deq te1 H1 ext1 td1 m1 hPost1 _ => ?_⟩, fun _ _ h => h⟩
  have hPre1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep0)
    (fun q => by simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
    (v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1)
  have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H1 :=
    LkHeapLeOn.trans hLe0 (hPost1.1.2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLeH1 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) H H1 := hPost1.1.2
  have hCur1 := liveExprIn_mono_on hLeH1 (heapClosed_reach H _) (TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
    simp only [bagSingle, ↓reduceIte]; omega)) hCurL0
  have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, ?_⟩
  dsimp only
  by_cases hte1 : te1 ≠ 0#32
  · rw [ite_eq_left hte1]
    exact hDone cur i sh ln ng te1 te1 ta lctxN0 H1 ext1 td1 m1 htaL hngLe hLe01
      (fun _ => hCurNe) (fun _ => ⟨_, hCur1⟩) hPre1
  · rw [ite_eq_right hte1]
    by_cases hdeq : deq = 0#32
    · rw [ite_eq_left hdeq]
      exact hDone cur i sh ln ng 13#32 te1 ta lctxN0 H1 ext1 td1 m1 htaL hngLe hLe01
        (fun _ => hCurNe) (fun _ => ⟨_, hCur1⟩) hPre1
    · rw [ite_eq_right hdeq]
      have hLh1 : LkLiveHeapInv rt H1 m1 :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      obtain ⟨bdP1, hBdL1, eBd1, hGetBd1⟩ := v2_pos_forall_body_get (rt := rt) hCur1
      refine v2Obs_call1_of_has hGet (hGetBd1 m1 hLh1 _ _ ?_)
      dsimp only
      refine ⟨par[i.toNat]'hjl,
        LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
          td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
          cell (t := i32) (st + 164#64) te1 ⋆ sfLocalCtxMem (st + 168#64) sh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
          sfNameGenMem (st + 192#64) ngPfx ng ⋆ cell64 (st + 216#64) nindices ⋆
          RsP ⋆ array64 (st + 2096#64) ta ⋆
          v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F,
        by rw [hAddrP]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
           rw [hSP] at hm1; fperm hm1, ?_⟩
      dsimp only
      have hLe01_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H1 :=
        hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
      have hPar1 := liveExprIn_mono_on hLe01_k (heapClosed_reach H0 _) hParR0 hParL0
      have hParR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr cur) Rkeep0)))))
          (par[i.toNat]'hjl) :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01_k
            (fun _ hq => TwoZoneReach.root hq) _ hParR0)
      have hBdR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) bdP1 :=
        TwoZoneReach.step (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) eBd1
      refine ⟨_, v2_pos_inst1_step hInst hBdL1 hBdR1 hPar1 hParR1 hPre1
        fun nxt H2 m2 hSub12 hNxtL hPre2 => ?_, fun _ _ h => h⟩
      have hPre2s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr nxt) Rkeep0)) (fun q => by simp only [bagAdd]; omega) hPre2
      refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre2s fun _ H3 m3 hLe23 hPre3 => ?_,
        fun _ _ h => h⟩
      have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H3 :=
        LkHeapLeOn.trans hLe01 (LkHeapLeOn.trans (hSub12.anti fun _ _ => trivial)
          (hLe23.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
              (LkHeapLeOn.trans hLe01 (hSub12.anti fun _ _ => trivial))
              (fun _ hq => TwoZoneReach.root hq) p hp)))
      dsimp only
      by_cases hnx0 : nxt = 0#64
      · rw [ite_eq_left hnx0]
        exact hDone 0#64 i sh ln ng 15#32 te1 ta lctxN0 H3 ext1 td1 m3 htaL hngLe hLe03
          (fun h => absurd h (by decide)) (fun h => absurd rfl h) (hnx0 ▸ hPre3)
      · rw [ite_eq_right hnx0]
        have hNxt3 := liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnx0]
          simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL hnx0)
        exact hNext nxt te1 H3 ext1 td1 _ m3 hnx0 hNxt3 hLe03 hPre3

private theorem lcq_teleLoop_walk {Γc : Env}
    {st rt pool envRaw stRaw sh nparams indName indConst ngPfx nindices lparams origTy ctors rl rn :
      BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par seen lctxN0 : List (BitVec 64)} {ed : LkDecodeEnvData} {Rrest : Bag}
    {indNm pfxNm : LkName} {indConstE : LkExpr} {uRes : LkLevel}
    {F : Mem 64 → Prop} {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxTy : Γc.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γc.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γc.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γc.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γc.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16)
    (H0 : LkHeapMap)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indConst)
    (hRl0 : LiveLevelIn H0 rl uRes)
    (hRlR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) rl)
    (hPar0 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H0 (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H0 lctxN0 fid ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par[j]'hjl))
    (hLctx0 : LiveLctxChainMemSafe H0 lctxN0 sh)
    {ngCap : Nat} (hngCap : ngCap ≤ 0xFFFFFFFF)
    (hDone : ∀ (cur i lh ln ng : BitVec 64) (rc te : BitVec 32)
      (ta lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (m : Mem 64),
      ta.length = 32 → ng.toNat ≤ ngCap →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H →
      (rc = 0#32 → cur ≠ 0#64) →
      (cur ≠ 0#64 → ∃ curE, LiveExprIn H cur curE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      onDone cur i rc m) :
    let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
    ∀ (k : Nat) (cur i lh ln ng : BitVec 64) (te : BitVec 32)
      (ta lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (curE : LkExpr) (m : Mem 64),
      nparams.toNat + 65 - i.toNat ≤ k → i.toNat ≤ nparams.toNat + 64 →
      ta.length = 32 →
      ng.toNat + (64 - (i.toNat - nparams.toNat)) * 257 ≤ ngCap →
      (i.toNat < nparams.toNat → lh = sh ∧ lctxN = lctxN0) →
      cur ≠ 0#64 → LiveExprIn H cur curE →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag Rkeep0))) H0 H →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep0)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      v2IndCtorTeleLoop Γc st rt onDone k cur i m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Rkeep0E := bagAdd ed.bag Rkeep0
  have hPfxNe : ngPfx ≠ 0#64 := v2_pos_liveName_ne_zero hPfx0
  have hShR0 : sh ≠ 1#64 → HeapReach H0 (rcSupp Rkeep0E) sh := fun _ =>
    TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hLctx0).1
      simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
      simp only [bagSingle, ↓reduceIte]; omega)
  dsimp only
  intro k; induction k with
  | zero => intro _ i _ _ _ _ _ _ _ _ _ _ _ hk hi; omega
  | succ k ih =>
    intro cur i lh ln ng te ta lctxN H ext td curE m hk hiLe htaL hngB hParLctx hCurNe hCurL
      hLe0 hPre
    have hLe0_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H :=
      hLe0.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
    have hLift0 : ∀ {S : Bag} (p : BitVec 64), (∀ q, Rkeep0 q ≤ S q) →
        HeapReach H0 (rcSupp Rkeep0) p → HeapReach H (rcSupp S) p := fun p hle hp =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hle q; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k
          (fun _ hq => TwoZoneReach.root hq) p hp)
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨_, _, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hCurL
    obtain ⟨hdrC, _, htgC, _, _, hmHdrC⟩ := liveCtor_sep hLh hcCur
    unfold v2IndCtorTeleLoop
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun tag m1 => tag = BitVec.ofNat 32 tg ∧ m1 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcCur.2.1]; decide)]
          exact ⟨hdrC, _, by fperm hmHdrC,
            BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, htgC]), rfl⟩))
      fun tag m1 ⟨htag, hm1⟩ => ?_
    cases htag; cases hm1
    by_cases htg7 : BitVec.ofNat 32 tg = 7#32
    · rw [ite_eq_left htg7]
      have htg7N : tg = 7 := by
        have hlt : tg < 256 := by rw [← htgC]; exact hdrC.tag.isLt
        have h1 := congrArg BitVec.toNat htg7
        simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1
      obtain ⟨un, domE, bdE, bi, rfl⟩ := v2Obs_liveExprIn_tag7_s1 hCurL (htg7N ▸ hcCur)
      have hCurL0 : LiveExprIn H cur (.forallE un domE bdE bi) := hCurL
      rcases hCurL with ⟨unP, domP, bdP, hcPi, _, hDomL, hBdL⟩
      have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
      have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
      unfold v2IndCtorTeleStep
      refine v2Obs_call1_of_has hGet (hGetDom (by decide) m hLh _ _ ?_)
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm, ?_⟩
      dsimp only
      by_cases hultP : i.ult nparams = true
      · rw [ite_eq_left hultP]
        have hiLtP : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hultP
        obtain ⟨rfl, rfl⟩ := hParLctx hiLtP
        exact lcq_teleLoop_paramStep hGet hDec hLctxTy hDefEq hInst hnpLe hparL htaL hiLtP
          (by omega) hCurNe hCurL0 hDomL eDom hPar0 hLctx0 hLe0 hPre hDone
          fun nxt te1 H3 ext1 td1 _ m3 hnx0 hNxt3 hLe03 hPre3 => by
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
            have hSubZ1 : (i + 1#64).toNat - nparams.toNat = 0 := by rw [hi1]; omega
            have hSubZ0 : i.toNat - nparams.toNat = 0 := by omega
            exact ih nxt (i + 1#64) lh ln ng te1 ta lctxN H3 ext1 td1 _ m3
              (by rw [hi1]; omega) (by rw [hi1]; omega) htaL
              (by rw [hSubZ1]; rw [hSubZ0] at hngB; exact hngB)
              (fun _ => ⟨rfl, rfl⟩) hnx0 hNxt3 hLe03 hPre3
      · rw [ite_eq_right hultP]
        have hiGeP : nparams.toNat ≤ i.toNat := by
          simp only [BitVec.ult, decide_eq_true_eq, not_lt] at hultP; exact hultP
        refine ⟨nparams, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm, ?_⟩
        dsimp only
        have hSubI : (i - nparams).toNat = i.toNat - nparams.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hiGeP)
        by_cases hlt64 : ¬ ((i - nparams).ult 64#64 = true)
        · rw [ite_eq_left hlt64]
          exact hDone cur i lh ln ng 13#32 te ta lctxN H ext td m htaL (by omega) hLe0
            (fun _ => hCurNe) (fun _ => ⟨_, hCurL0⟩) hPre
        · rw [ite_eq_right hlt64]
          have hSubLt64 : i.toNat - nparams.toNat < 64 := by
            have h1 := Classical.not_not.mp hlt64; simpa [BitVec.ult, hSubI] using h1
          have hDomR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) domP :=
            TwoZoneReach.step (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
              simp only [bagSingle, ↓reduceIte]; omega)) eDom
          refine ⟨_, hInfer (st, domP, ()) m _ _ ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td,
            lctxN, bagAdd (v2BagOfOptPtr cur) Rkeep0, domE, _, hPre, hDomL, hDomR,
            fun dty te1 H1 ext1 td1 m1 hPost1 _ hDtyOk => ?_⟩, fun _ _ h => h⟩
          have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
          have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H1 :=
            LkHeapLeOn.trans hLe0 (hPost1.1.2.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
                (fun _ hq => TwoZoneReach.root hq) p hp))
          have hCur1 := liveExprIn_mono_on hPost1.1.2 (heapClosed_reach H _) (TwoZoneReach.root (by
            simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
            simp only [bagSingle, ↓reduceIte]; omega)) hCurL0
          dsimp only
          by_cases hdty0 : dty = 0#64
          · rw [ite_eq_left hdty0]
            have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
            refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, ?_⟩
            exact hDone cur i lh ln ng te1 te1 ta lctxN H1 ext1 td1 m1 htaL (by omega) hLe01
              (fun _ => hCurNe) (fun _ => ⟨_, hCur1⟩)
              (v2_pos_tcPre_rebag (fun q => by
                simp only [hdty0, Rkeep0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
                hPre1)
          · rw [ite_eq_right hdty0]
            obtain ⟨_, dtyE, hDtyL⟩ := hDtyOk hdty0
            refine ⟨_, hSort (st, dty, ()) m1 _ _ ⟨envRaw, stRaw, lh, ln, te1, H1, ext1, ed, td1,
              lctxN, bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr cur) Rkeep0), dtyE, _, hPre1,
              hDtyL, TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hdty0]
                simp only [bagSingle, ↓reduceIte]; omega),
              fun ds te2 H2 ext2 td2 m2 hPost2 _ hDsOk => ?_⟩, fun _ _ h => h⟩
            have hPre2 := v2Obs_tcPost_to_tcPre hPre1.1 hPre1.2.1 hPre1.2.2.1 hPost2
            have hPre2s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr dty)
              (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep0)))
              (fun q => by simp only [bagAdd]; omega) hPre2
            refine ⟨_, v2_pos_dec_extra_step hDec hdty0 hPre2s fun _ H3 m3 hLe23 hPre3 => ?_,
              fun _ _ h => h⟩
            have hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) H1 H3 :=
              LkHeapLeOn.trans (hPost2.1.2.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (hLe23.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
                    (hPost2.1.2.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (fun _ hq => TwoZoneReach.root hq) p hp))
            have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H3 :=
              LkHeapLeOn.trans hLe01 (hLe13.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01
                  (fun _ hq => TwoZoneReach.root hq) p hp))
            have hCur3 := liveExprIn_mono_on hLe13 (heapClosed_reach H1 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
              simp only [bagSingle, ↓reduceIte]; omega)) hCur1
            dsimp only
            by_cases hds0 : ds = 0#64
            · rw [ite_eq_left hds0]
              have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
              refine ⟨te2, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3, ?_⟩
              exact hDone cur i lh ln ng te2 te2 ta lctxN H3 ext2 td2 m3 htaL (by omega) hLe03
                (fun _ => hCurNe) (fun _ => ⟨_, hCur3⟩)
                (v2_pos_tcPre_rebag (fun q => by
                  simp only [hds0, Rkeep0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
                  hPre3)
            · rw [ite_eq_right hds0]
              obtain ⟨_, uDs, hDs2⟩ := hDsOk hds0
              have hDs3 := liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hds0]
                simp only [bagSingle, ↓reduceIte]; omega)) hDs2
              have hLe03_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H3 :=
                hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
              have hRl3 := liveLevelIn_mono_on hLe03_k (heapClosed_reach H0 _) hRlR0 hRl0
              have hRlR3 : HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr cur) Rkeep0))) rl :=
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03_k
                    (fun _ hq => TwoZoneReach.root hq) rl hRlR0)
              have hF3Eq : v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par
                  ta (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F) =
                  (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆
                    cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
                    cell (t := i32) (st + 156#64) hasLE ⋆
                    (cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                     cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
                     cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
                     array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
                     cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
                     cell64 (st + 128#64) rn ⋆ array64 (st + 1584#64) seen ⋆ F)) := by
                funext mx; apply propext; unfold v2IndPosExtraMem v2CcExtraMem
                constructor <;> intro h <;> fperm h
              refine lcq_fieldUniv_walk hGet hDec hGeq hNormZ hds0 hDs3 hRl3 hRlR3 (hF3Eq ▸ hPre3)
                (fun H4 m4 hLe34 hPre4u => ?_)
                (fun rcE H4 m4 _ hLe34 hPre4u =>
                  hDone cur i lh ln ng rcE te2 ta lctxN H4 ext2 td2 m4 htaL (by omega)
                    (LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by simp only [Rkeep0E, rcSupp, bagAdd] at hq ⊢; omega)
                      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03
                        (fun _ hq => TwoZoneReach.root hq) p hp)))
                    (fun _ => hCurNe)
                    (fun _ => ⟨_, liveExprIn_mono_on hLe34 (heapClosed_reach H3 _)
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
                        simp only [bagSingle, ↓reduceIte]; omega)) hCur3⟩)
                    (hF3Eq.symm ▸ hPre4u))
              have hPre4 := hF3Eq.symm ▸ hPre4u
              unfold v2IndCtorAfterUniv
              refine ⟨_, v2_pos_dec_extra_step hDec hds0 hPre4 fun _ H5 m5 hLe45 hPre5 => ?_,
                fun _ _ h => h⟩
              have hLe35 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd ed.bag
                  (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) H3 H5 :=
                LkHeapLeOn.trans (hLe34.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (hLe45.anti fun p hp => heapReach_mono_roots
                    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H3 _)
                      (hLe34.anti fun _ => heapReach_mono_roots fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (fun _ hq => TwoZoneReach.root hq) p hp))
              have hLe05 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H5 :=
                LkHeapLeOn.trans hLe03 (hLe35.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [Rkeep0E, rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03
                    (fun _ hq => TwoZoneReach.root hq) p hp))
              have hLe05_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H5 :=
                hLe05.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep0E, rcSupp, bagAdd] at hq ⊢; omega
              have hCur5 := liveExprIn_mono_on hLe35 (heapClosed_reach H3 _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
                simp only [bagSingle, ↓reduceIte]; omega)) hCur3
              have hLeH5 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
                  (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) H H5 :=
                LkHeapLeOn.trans hPost1.1.2 (LkHeapLeOn.trans
                  (hLe13.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _)
                    hPost1.1.2 (fun _ hq => TwoZoneReach.root hq) p hp)
                  (hLe35.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _)
                    (LkHeapLeOn.trans hPost1.1.2 (hLe13.anti fun p' hp' =>
                      heapReach_mono_leOn_sub (heapClosed_reach H _) hPost1.1.2
                        (fun _ hq => TwoZoneReach.root hq) p' hp'))
                    (fun _ hq => TwoZoneReach.root hq) p hp))
              have hDom5 : LiveExprIn H5 domP domE :=
                liveExprIn_mono_on hLeH5 (heapClosed_reach H _) hDomR hDomL
              have hDomR5 : HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                    (bagAdd (v2BagOfOptPtr sh) Rrest)))))) domP :=
                heapReach_mono_roots (fun q hq => by
                  simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH5
                    (fun _ hq => TwoZoneReach.root hq) domP hDomR)
              have hPre5p := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
                (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest)))
                (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre5
              have hLift5 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
                  HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                      (bagAdd (v2BagOfOptPtr sh) Rrest)))))) p := fun p hp =>
                heapReach_mono_roots (fun q hq => by
                  simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05_k
                    (fun _ hq => TwoZoneReach.root hq) p hp)
              refine ⟨_, v2_cc_check_pos_step hPos hNgNe hnpLe hniLe hparL htaL (by omega)
                hPre5p hDom5 hDomR5
                (liveExprIn_mono_on hLe05_k (heapClosed_reach H0 _) hIndCR0 hIndC0)
                (hLift5 indConst hIndCR0)
                (liveNameIn_mono_on hLe05_k (heapClosed_reach H0 _) hIndNmR0 hIndNm0)
                (hLift5 indName hIndNmR0)
                (liveNameIn_mono_on hLe05_k (heapClosed_reach H0 _) (TwoZoneReach.root (by
                  simp only [Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hPfxNe]
                  simp only [bagSingle, ↓reduceIte]; omega)) hPfx0)
                (fun j hj hjl => let ⟨_, hpL, _, hpR⟩ := hPar0 j hj hjl
                  ⟨_, liveExprIn_mono_on hLe05_k (heapClosed_reach H0 _) hpR hpL, hLift5 _ hpR⟩)
                fun prc te6 ng6 ta6 H6 ext6 td6 m6 hta6 hng6 hPres56 hPre6p => ?_, fun _ _ h => h⟩
              have hLe06 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H6 :=
                LkHeapLeOn.trans hLe05 (hPres56.2.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05
                    (fun _ hq => TwoZoneReach.root hq) p hp))
              have hLe06_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H6 :=
                hLe06.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
              have hCur6 := liveExprIn_mono_on hPres56.2 (heapClosed_reach H5 _)
                (TwoZoneReach.root (by
                  simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
                  simp only [bagSingle, ↓reduceIte]; omega)) hCur5
              dsimp only
              by_cases hprc : prc ≠ 0#32
              · rw [ite_eq_left hprc]
                exact hDone cur i lh ln ng6 prc te6 ta6 lctxN H6 ext6 td6 m6 hta6 (by omega) hLe06
                  (fun _ => hCurNe) (fun _ => ⟨_, hCur6⟩)
                  (v2_pos_tcPre_rebag (fun q => by simp only [bagAdd]; omega) hPre6p)
              · rw [ite_eq_right hprc]
                have hPfx6 := liveNameIn_mono_on hLe06_k (heapClosed_reach H0 _) (TwoZoneReach.root
                  (by simp only [Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hPfxNe]
                      simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
                refine ⟨_, v2_pos_mk_local_step hMkLoc hNgNe (by omega) hPfx6 hCur6
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
                    simp only [bagSingle, ↓reduceIte]; omega)) hPre6p
                  fun loc H7 lh7 ln7 ng7 lctxN7 m7 hLe67 hng7 hLocOk hPre7p => ?_, fun _ _ h => h⟩
                have hLe07 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H7 :=
                  LkHeapLeOn.trans hLe06 (hLe67.anti fun p hp => heapReach_mono_roots
                    (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06
                      (fun _ hq => TwoZoneReach.root hq) p hp))
                have hng7Le : ng7.toNat ≤ ng6.toNat + 1 := by
                  rcases hng7 with rfl | rfl
                  · omega
                  · rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : ng6.toNat + 1 < 2^64)]
                have hCur7 := liveExprIn_mono_on hLe67 (heapClosed_reach H6 _)
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
                    simp only [bagSingle, ↓reduceIte]; omega)) hCur6
                dsimp only
                by_cases hloc0 : loc = 0#64
                · rw [ite_eq_left hloc0]
                  exact hDone cur i lh7 ln7 ng7 15#32 te6 ta6 lctxN7 H7 ext6 td6 m7 hta6
                    (by omega) hLe07 (fun _ => hCurNe) (fun _ => ⟨_, hCur7⟩)
                    (v2_pos_tcPre_rebag (fun q => by
                      simp only [hloc0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
                      hPre7p)
                · rw [ite_eq_right hloc0]
                  obtain ⟨fidL, hLocL⟩ := hLocOk hloc0
                  have hm7 := hPre7p.2.2.2.2.2.2.2.2.2.2.2
                  have hLh7 : LkLiveHeapInv rt H7 m7 :=
                    lkTwoZoneExt_to_liveHeapInv (by fperm hm7)
                      hPre7p.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                  obtain ⟨bdP7, hBdL7, eBd7, hGetBd7⟩ := v2_pos_forall_body_get (rt := rt) hCur7
                  refine v2Obs_call1_of_has hGet (hGetBd7 m7 hLh7 _ _ ?_)
                  have hPre7 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
                    (bagAdd (v2BagOfOptPtr cur) Rkeep0))
                    (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre7p
                  have hBdR7 : HeapReach H7 (rcSupp (bagAdd td6.bag (bagAdd ed.bag
                      (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
                        (bagAdd (v2BagOfOptPtr cur) Rkeep0)))))) bdP7 :=
                    TwoZoneReach.step (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
                      simp only [bagSingle, ↓reduceIte]; omega)) eBd7
                  have hLocR7 : HeapReach H7 (rcSupp (bagAdd td6.bag (bagAdd ed.bag
                      (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
                        (bagAdd (v2BagOfOptPtr cur) Rkeep0)))))) loc :=
                    TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hloc0]
                      simp only [bagSingle, ↓reduceIte]; omega)
                  refine ⟨_, v2_pos_inst1_step hInst hBdL7 hBdR7 hLocL hLocR7 hPre7
                    fun nxt H8 m8 hSub78 hNxtL hPre8 => ?_, fun _ _ h => h⟩
                  have hPre8s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
                    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep0)))
                    (fun q => by simp only [bagAdd]; omega) hPre8
                  refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre8s fun _ H9 m9 hLe89 hPre9 => ?_,
                    fun _ _ h => h⟩
                  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre9 fun _ H10 m10 hLe910 hPre10 =>
                    ?_, fun _ _ h => h⟩
                  have hLe810 : LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd ed.bag
                      (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr nxt) Rkeep0))))) H8 H10 :=
                    LkHeapLeOn.trans (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (hLe910.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                        (heapReach_mono_leOn_sub (heapClosed_reach H8 _)
                          (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega)
                          (fun _ hq => TwoZoneReach.root hq) p hp))
                  have hLe010 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H10 :=
                    LkHeapLeOn.trans hLe07 (LkHeapLeOn.trans (hSub78.anti fun _ _ => trivial)
                      (hLe810.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [Rkeep0E, rcSupp, bagAdd] at hq ⊢; omega)
                        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                          (LkHeapLeOn.trans hLe07 (hSub78.anti fun _ _ => trivial))
                          (fun _ hq => TwoZoneReach.root hq) p hp)))
                  dsimp only
                  by_cases hnx0 : nxt = 0#64
                  · rw [ite_eq_left hnx0]
                    exact hDone 0#64 i lh7 ln7 ng7 15#32 te6 ta6 lctxN7 H10 ext6 td6 m10 hta6
                      (by omega) hLe010 (fun h => absurd h (by decide)) (fun h => absurd rfl h)
                      (hnx0 ▸ hPre10)
                  · rw [ite_eq_right hnx0]
                    have hNxt10 := liveExprIn_mono_on hLe810 (heapClosed_reach H8 _)
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnx0]
                        simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL hnx0)
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add]
                      simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
                    have hSub1 : (i + 1#64).toNat - nparams.toNat = i.toNat - nparams.toNat + 1 :=
                      by rw [hi1]; omega
                    exact ih nxt (i + 1#64) lh7 ln7 ng7 te6 ta6 lctxN7 H10 ext6 td6 _ m10
                      (by rw [hi1]; omega) (by rw [hi1]; omega) hta6 (by rw [hSub1]; omega)
                      (fun h => absurd h (by rw [hi1]; omega)) hnx0 hNxt10 hLe010 hPre10
    · rw [ite_eq_right htg7]
      exact hDone cur i lh ln ng 0#32 te ta lctxN H ext td m htaL (by omega) hLe0
        (fun _ => hCurNe) (fun _ => ⟨_, hCurL⟩) hPre

private theorem lcq_afterTele_walk {Γc : Env}
    {st rt pool envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ng nindices lparams origTy
      ctors rl rn cur i : BitVec 64} {rc0 te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN0 lctxN : List (BitVec 64)} {H0 H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {indNm : LkName} {indConstE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {onCont : BitVec 32 → Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hValApp : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxN0 sh)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indConst)
    (hPar0 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H0 (par[j]'hjl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par[j]'hjl))
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H)
    (hCurRc0 : rc0 = 0#32 → cur ≠ 0#64)
    (hCurOk : cur ≠ 0#64 → ∃ curE, LiveExprIn H cur curE)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hCont : ∀ (rcF : BitVec 32) (taF : List (BitVec 64)) (HF : LkHeapMap) (mF : Mem 64),
      taF.length = 32 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 HF →
      v2IndTcPre st rt pool envRaw stRaw sh sn te HF ext ed td lctxN0
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par taF
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mF →
      onCont rcF mF) :
    v2IndCtorAfterTele Γc st rt sh sn onCont cur i rc0 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Rkeep0E := bagAdd ed.bag Rkeep0
  have hLe0_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H :=
    hLe0.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
  have hFinish : ∀ (rc2 : BitVec 32) (ta2 : List (BitVec 64)) (m2 : Mem 64),
      ta2.length = 32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep0)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 →
      (if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ =>
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2))))) m2
       else v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2)))) m2) := by
    intro rc2 ta2 m2 hta2 hPre2
    have hRestLctx : ∀ (H3 : LkHeapMap) (m3 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H3 →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed td lctxN Rkeep0
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3 →
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2)))) m3 := by
      intro H3 m3 hLe03 hPre3
      have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨lh, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm3; fperm hm3, ?_⟩
      refine ⟨lh, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm3; fperm hm3,
        fun m3a hm3a => ?_⟩
      have h176 : st + 168#64 + 8#64 = st + 176#64 := by bv_omega
      refine ⟨ln,
        cell64 (st + 168#64) sh ⋆ LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 168#64 + 16#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F) ⋆
          td.mem (H3, ext) stRaw rt pool envRaw ⋆ ed.mem (H3, ext) envRaw,
        by rw [h176] at hm3a; fperm hm3a, fun m3b hm3b => ?_⟩
      have hLhNe0 : lh ≠ 0#64 := (v2_pos_lctx_live_info hPre3.2.2.2.2.2.2.2.1).1
      have hLctx3 : LiveLctxChainMemSafe H3 lctxN0 sh := by
        cases hLctx0 with
        | nil => exact .nil
        | cons hnin hc hEnt htl =>
          exact liveLctxChainMemSafe_mono_on hLe03 (heapClosed_reach H0 _) (TwoZoneReach.root (by
            simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt htl)
      have hInv3s : v2HeapInv H3 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) := by
        have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rkeep0)) =
            bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) := by
          funext q; simp only [Rkeep0, bagAdd]; omega
        exact hEq ▸ hPre3.2.2.2.2.2.2.2.2.1
      have hSp3s : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
          (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) :=
        v2Obs_extSplit_dom_eq hPre3.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h0 =>
          v2Obs_cell64_dom_eq (st + 168#64) lh sh (F := cell64 (st + 168#64 + 8#64) sn ⋆
            cell64 (st + 168#64 + 16#64) pool ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            cell (t := i32) (st + 164#64) te ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mx
            (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx; fperm hmx) fun mx1 hmx1 =>
          v2Obs_cell64_dom_eq (st + 168#64 + 8#64) ln sn (F := cell64 (st + 168#64) lh ⋆
            cell64 (st + 168#64 + 16#64) pool ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            cell (t := i32) (st + 164#64) te ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mx1
            (by fperm hmx1) fun mx2 hmx2 =>
            h0 mx2 (by unfold v2IndTcOuterMem sfLocalCtxMem; fperm hmx2)
      have hPre3s : v2IndTcPre st rt pool envRaw stRaw sh sn te H3 ext ed td lctxN0
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3b :=
        ⟨hPre3.1, hPre3.2.1, hPre3.2.2.1, hPre3.2.2.2.1, hPre3.2.2.2.2.1, hPre3.2.2.2.2.2.1,
         hPre3.2.2.2.2.2.2.1, hLctx3, hInv3s, hSp3s,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSp3s q c hq
           mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
         by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem; rw [h176]; fperm hm3b⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hLhNe0 hPre3s fun _ H4 m4 hLe34 hPre4 => ?_,
        fun _ _ h => h⟩
      have hLe04 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H4 :=
        LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03
            (fun _ hq => TwoZoneReach.root hq) p hp))
      exact hCont rc2 ta2 H4 m4 hta2 hLe04 hPre4
    by_cases hcn : cur ≠ 0#64
    · rw [ite_eq_left hcn]
      refine ⟨_, v2_pos_dec_extra_step hDec hcn hPre2 fun _ H3 m3 hLe23 hPre3 =>
        hRestLctx H3 m3 (LkHeapLeOn.trans hLe0 (hLe23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
            (fun _ hq => TwoZoneReach.root hq) p hp))) hPre3, fun _ _ h => h⟩
    · rw [ite_eq_right hcn]
      have h0 : cur = 0#64 := Classical.not_not.mp hcn
      exact hRestLctx H m2 hLe0 (v2_pos_tcPre_rebag (fun q => by
        simp only [h0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega) hPre2)
  have hAfterNp : ∀ (rc1 : BitVec 32), (rc1 = 0#32 → cur ≠ 0#64) →
      (if rc1 = 0#32 then
        v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, 0#64, ()) (fun vid m2 =>
          (if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ =>
            v2Rd64 (st + 168#64) (fun oldH =>
              v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                  (fun _ => onCont (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32
                    else 0#32)))))) m2
           else v2Rd64 (st + 168#64) (fun oldH =>
              v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                  (fun _ => onCont (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32
                    else 0#32))))) m2)) m
       else if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ =>
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc1))))) m
       else v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc1)))) m) := by
    intro rc1 hCur1
    by_cases hr1 : rc1 = 0#32
    · rw [ite_eq_left hr1]
      have hcn : cur ≠ 0#64 := hCur1 hr1
      obtain ⟨curE, hCurE⟩ := hCurOk hcn
      have hLiftH : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
          HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) p := fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k
            (fun _ hq => TwoZoneReach.root hq) p hp)
      refine ⟨_, v2_pos_valid_app_step hValApp hnpLe hniLe hparL htaL hPre hCurE
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcn]
          simp only [bagSingle, ↓reduceIte]; omega))
        (liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hIndCR0 hIndC0) (hLiftH _ hIndCR0)
        (liveNameIn_mono_on hLe0_k (heapClosed_reach H0 _) hIndNmR0 hIndNm0) (hLiftH _ hIndNmR0)
        (fun j hj hjl => let ⟨_, hpL, hpR⟩ := hPar0 j hj hjl
          ⟨_, liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hpR hpL, hLiftH _ hpR⟩)
        fun vid taV mV _ htaV hPreV =>
          hFinish (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32)
            taV mV htaV hPreV, fun _ _ h => h⟩
    · rw [ite_eq_right hr1]; exact hFinish rc1 ta m htaL hPre
  unfold v2IndCtorAfterTele
  by_cases hr0 : rc0 = 0#32
  · rw [ite_eq_left hr0]
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
      ?_⟩
    dsimp only
    by_cases hlt : i.ult nparams = true
    · rw [ite_eq_left hlt]; exact hAfterNp 13#32 (fun h => absurd h (by decide))
    · rw [ite_eq_right hlt]; exact hAfterNp 0#32 (fun _ => hCurRc0 hr0)
  · rw [ite_eq_right hr0]; exact hAfterNp rc0 hCurRc0

private theorem lcq_checkCtorsEnd_walk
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
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn : BitVec 64} {te isImp hasPrj hasLE rc : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rown : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m) :
    v2IndCheckCtorsEnd (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (fun r m3 => r.1 = 0#32 →
        ∀ envRaw' H3 ext3 ed3 R_c R_e,
          (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 →
          sfSafeEnvInv (H3, ext3) envRaw' ed3 →
          (ed3.mem (H3, ext3) envRaw' ⋆ R_e) m3 →
          v2ObsEnvMetaMatch ed3 lkenv) rc m := by
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCheckCtorsEnd
  refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
    ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
      ?_⟩⟩⟩
  let RnonE := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)
  have hInvS : v2HeapInv H (bagAdd ed.bag RnonE) := by
    have hEq : bagAdd ed.bag RnonE = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rown)) := by funext q; simp only [RnonE, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  let Fer := td.mem (H, ext) stRaw rt pool envRaw ⋆
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))
  have hFrE : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆ Fer) := fun q c hq mx hmx =>
    hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem; dsimp only [Fer] at hmx; fperm hmx)
  have hmE : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ Fer) m := by
    unfold v2IndTcSliceMem at hm0; dsimp only [Fer]; fperm hm0
  have hIndR' : HeapReach H (rcSupp RnonE) indName :=
    heapReach_mono_roots (fun q hq => by simp only [RnonE, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR
  obtain ⟨Qer, hQer, hker⟩ := v2LiveCore_envErase_qiBit_of_canon (pool := pool) deps api hL2Sub ro
    hL1Le hB128 hL1Wf hSemM hSemA (ci := .axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) rfl hIndAbs
    hPre.2.2.2.1 hPre.2.2.2.2.2.1 hIndNm hIndR' hInvS hFrE hmE hAl hSlot
  refine ⟨Qer, hQer, fun r m3 hq _ envRaw' H3 ext3 ed3 R_c R_e hCell hEnv3 hEd3 => ?_⟩
  obtain ⟨H', ed', _, _, _, hEnv', _, _, _, hm3, _, _, hQiBit, hTlEq⟩ := hker r m3 hq
  have hEqEnv : envRaw' = envRaw :=
    Option.some.inj ((loadVal_cell64 hCell).symm.trans
      (loadVal_cell64 (by dsimp only [Fer] at hm3; unfold v2IndTcOuterMem at hm3; fperm hm3)))
  subst envRaw'
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) ed'.qi ⋆
      cell (t := i32) (envRaw + 36#64) ed'.tl ⋆ RF) m3 := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp (by fperm hm3 :
      (ed'.mem (H', ext) envRaw ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ Fer)) m3)
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed'.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv'.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hmEd'⟩ := hEdCells
  exact v2LiveCore_envMeta_of_cells hEnv3 hEd3 hmEd'
    (by rw [hQiBit]; exact hMeta.1) (by rw [hTlEq]; exact hMeta.2)

private theorem lcq_ctorOnFresh_runTele {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn cs ctyP : BitVec 64} {te3 isImp hasPrj hasLE : BitVec 32}
    {par ta seen1 lctxN : List (BitVec 64)} {H H6 : LkHeapMap} {ext3 : AllocMap}
    {ed : LkDecodeEnvData} {td3 : LkDecodeTcStateData} {Rrest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor}
    {pfxNm : LkName} {uRes : LkLevel} {F : Mem 64 → Prop} {m6 : Mem 64}
    {onCont : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxTy : Γc.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γc.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γc.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γc.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γc.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hValApp : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hngB : ngIdx.toNat + 16640 ≤ 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) rl)
    (hCtyL : LiveExprIn H ctyP c0.type)
    (hCtyR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ctyP)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par[j]'hjl))
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hLe26 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H6)
    (hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te3 H6 ext3 ed td3 lctxN
      (bagAdd (v2BagOfOptPtr ctyP) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) m6)
    (hNext : ∀ (rc2 teF : BitVec 32) (ngF : BitVec 64) (ta2 : List (BitVec 64))
      (HG : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData) (mG : Mem 64),
      ta2.length = 32 → ngF.toNat ≤ ngIdx.toNat + 16640 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H HG →
      v2IndTcPre st rt pool envRaw stRaw lh ln teF HG extF ed tdF lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) mG →
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl => onCont tl rc2) mG) :
    ∃ kt, v2IndCtorTeleLoop Γc st rt
      (v2IndCtorAfterTele Γc st rt lh ln fun rc2 =>
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
          onCont tl rc2)
      kt ctyP 0#64 m6 := by
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  have hLe26_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H6 :=
    hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega
  have hLift26 : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach H6 (rcSupp Rkeep) p :=
    fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _) hLe26_k
      (fun _ hq => TwoZoneReach.root hq) p hp
  have hLhR2 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) lh := fun _ =>
    TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hLctx0).1
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
      simp only [bagSingle, ↓reduceIte]; omega)
  have hCty6 := liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hCtyR hCtyL
  have hCtyNe : ctyP ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hCty6).1
  refine ⟨nparams.toNat + 65, lcq_teleLoop_walk hTag hGet hDec hLctxTy hDefEq
    hInst hInfer hSort hGeq hNormZ hPos hMkLoc hst192 hnpLe hniLe hparL H6
    (liveNameIn_mono_on hLe26_k (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep, Rown, rcSupp, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
    (liveNameIn_mono_on hLe26_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift26 indName hIndNmR)
    (liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hIcR hIc) (hLift26 ic hIcR)
    (liveLevelIn_mono_on hLe26_k (heapClosed_reach H _) hRlR hRl) (hLift26 rl hRlR)
    (fun j hj hjl => let ⟨fid, hpL, hpIn, hpR⟩ := hParF j hj hjl
      ⟨fid, liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hpR hpL,
        v2FvarInLctx_mono hLe26 hLctx0 hLhR2 hpIn, hLift26 _ hpR⟩)
    hPre6.2.2.2.2.2.2.2.1 (ngCap := ngIdx.toNat + 16640) hngB
    (fun curF iF lhF lnF ngF rcT teF taF lctxNF HF extF tdF mF htaF hngF
      hLe6F hCurRcF hCurOkF hPreF =>
      lcq_afterTele_walk hDec hValApp hnpLe hniLe hparL htaF hPre6.2.2.2.2.2.2.2.1
        (liveNameIn_mono_on hLe26_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift26 indName hIndNmR)
        (liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hIcR hIc) (hLift26 ic hIcR)
        (fun j hj hjl => let ⟨fid, hpL, _, hpR⟩ := hParF j hj hjl
          ⟨fid, liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hpR hpL, hLift26 _ hpR⟩)
        hLe6F hCurRcF hCurOkF hPreF
        fun rc2 ta2 HG mG hta2 hLe6G hPreG => by
          have hLe2G : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H HG :=
            LkHeapLeOn.trans hLe26 (hLe6G.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H _) hLe26
                (fun _ hq => TwoZoneReach.root hq) p hp)
          exact hNext rc2 teF ngF ta2 HG extF tdF mG hta2 hngF hLe2G hPreG)
    (nparams.toNat + 65) ctyP 0#64 lh ln ngIdx te3 ta lctxN H6 ext3 td3 c0.type m6
    (by have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0]; omega)
    (by have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0]; omega) htaL
    (by have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0, Nat.zero_sub]; omega)
    (fun _ => ⟨rfl, rfl⟩) hCtyNe hCty6 (LkHeapLeOn.refl _ H6) hPre6⟩

private theorem lcq_ctorOnFresh_afterChk {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn cs ctyP chk : BitVec 64} {te3 isImp hasPrj hasLE : BitVec 32}
    {par ta seen1 lctxN : List (BitVec 64)} {H H3 : LkHeapMap} {ext3 : AllocMap}
    {ed : LkDecodeEnvData} {td3 : LkDecodeTcStateData} {Rrest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor}
    {pfxNm : LkName} {uRes : LkLevel} {F : Mem 64 → Prop} {m3 : Mem 64}
    {onCont : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxTy : Γc.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γc.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γc.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γc.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γc.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hValApp : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hngB : ngIdx.toNat + 16640 ≤ 0xFFFFFFFF)
    (hchk0 : chk ≠ 0#64)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) rl)
    (hCtyL : LiveExprIn H ctyP c0.type)
    (hCtyR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ctyP)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par[j]'hjl))
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hLe23 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H3)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te3 H3 ext3 ed td3 lctxN
      (bagAdd (v2BagOfOptPtr chk) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) m3)
    (hNext : ∀ (rc2 teF : BitVec 32) (ngF : BitVec 64) (ta2 : List (BitVec 64))
      (HG : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData) (mG : Mem 64),
      ta2.length = 32 → ngF.toNat ≤ ngIdx.toNat + 16640 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H HG →
      v2IndTcPre st rt pool envRaw stRaw lh ln teF HG extF ed tdF lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) mG →
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl => onCont tl rc2) mG) :
    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ =>
      v2Rd64 (st + 168#64) fun sh =>
        v2Rd64 (st + 176#64) fun sn =>
          v2Call0 Γc "lk_inc" [i64] (sh, ()) <|
            v2Call0 Γc "lk_inc" [i64] (ctyP, ()) fun m15 =>
              ∃ kt, v2IndCtorTeleLoop Γc st rt
                (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
                  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
                    onCont tl rc2)
                kt ctyP 0#64 m15) m3 := by
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  refine ⟨_, v2_pos_dec_extra_step hDec hchk0 hPre3
    fun _ H4 m4 hLe34 hPre4 => ?_, fun _ _ h => h⟩
  have hLe24 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H4 :=
    LkHeapLeOn.trans hLe23 (hLe34.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe23
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe24_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H4 :=
    hLe24.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
  have h176 : st + 168#64 + 8#64 = st + 176#64 := by bv_omega
  refine ⟨lh, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm4; fperm hm4,
    ⟨ln, LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3 ⋆
      td3.mem (H4, ext3) stRaw rt pool envRaw ⋆ ed.mem (H4, ext3) envRaw ⋆
      cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
      cell (t := i32) (st + 164#64) te3 ⋆ cell64 (st + 168#64) lh ⋆
      cell64 (st + 168#64 + 16#64) pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F),
    by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm4
       rw [h176] at hm4; fperm hm4,
    ?_⟩⟩
  have hLhNe0 := (v2_pos_lctx_live_info hPre4.2.2.2.2.2.2.2.1).1
  have hLhObj := (v2_pos_lctx_live_info hPre4.2.2.2.2.2.2.2.1).2.1
  have hLhR4 : HeapReach H4 (rcSupp (bagAdd td3.bag
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)))) lh :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe0]
      simp only [bagSingle, ↓reduceIte]; omega)
  refine ⟨_, v2_pos_inc_step hInc hLhNe0 hPre4 hLhObj (Or.inr (Or.inr hLhR4))
    fun m5 hLe45 hPre5 => ?_, fun _ _ h => h⟩
  let H5 := H4.incAtN lh 1
  have hLe25 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H5 :=
    LkHeapLeOn.trans hLe24 (hLe45.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe24
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe25_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H5 :=
    hLe25.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hCty5 := liveExprIn_mono_on hLe25_k (heapClosed_reach H _) hCtyR hCtyL
  have hCtyNe : ctyP ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hCty5).1
  have hCtyR5 : HeapReach H5 (rcSupp (bagAdd td3.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) Rown))))) ctyP :=
    heapReach_mono_roots (fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe25_k
        (fun _ hq => TwoZoneReach.root hq) ctyP hCtyR)
  refine ⟨_, v2_pos_inc_step hInc hCtyNe hPre5 (liveExprIn_liveObjAtH hCty5)
    (Or.inr (Or.inr hCtyR5)) fun m6 hLe56 hPre6 => ?_, fun _ _ h => h⟩
  let H6 := H5.incAtN ctyP 1
  have hLe26 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H6 :=
    LkHeapLeOn.trans hLe25 (hLe56.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe25
        (fun _ hq => TwoZoneReach.root hq) p hp))
  exact lcq_ctorOnFresh_runTele hTag hGet hDec hLctxTy hDefEq hInst hInfer hSort hGeq hNormZ
    hPos hMkLoc hValApp hst192 hnpLe hniLe hparL htaL hngB hPfx hIndNm hIndNmR hIc hIcR hRl
    hRlR hCtyL hCtyR hParF hLctx0 hLe26 hPre6 hNext

private theorem lcq_ctorOnFresh_walk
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
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn cs seen_n cnmP ctyP : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {pfxNm : LkName} {uRes : LkLevel} {F : Mem 64 → Prop} {m : Mem 64}
    {onCont : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (_hseenL : seen.length = 64)
    (hSnLt : seen_n.toNat < seen.length) (hngB : ngIdx.toNat + 16640 ≤ 0xFFFFFFFF)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) lparams)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) rl)
    (hCtyL : LiveExprIn H ctyP c0.type)
    (hCtyR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ctyP)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par[j]'hjl))
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hNext : ∀ (rc2 te3 : BitVec 32) (ngF : BitVec 64) (ta2 : List (BitVec 64))
      (HG : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData) (mG : Mem 64),
      ta2.length = 32 → ngF.toNat ≤ ngIdx.toNat + 16640 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H HG →
      V2IndObsEnvTableAligned mG ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch HG ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te3 HG extF ed tdF lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnmP) F)) mG →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl => onCont tl rc2) mG) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Q_qi : Post [i32] := fun r m3 => r.1 = 0#32 →
      ∀ envRaw' H3 ext3 ed3 R_c R_e,
        (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 →
        sfSafeEnvInv (H3, ext3) envRaw' ed3 →
        (ed3.mem (H3, ext3) envRaw' ⋆ R_e) m3 →
        v2ObsEnvMetaMatch ed3 lkenv
    v2IndCtorOnFresh Γc st rt cs seen_n cnmP ctyP (v2IndCheckCtorsEnd Γc st rt Q_qi) onCont m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  let Q_qi : Post [i32] := fun r m3 => r.1 = 0#32 →
    ∀ envRaw' H3 ext3 ed3 R_c R_e,
      (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 →
      sfSafeEnvInv (H3, ext3) envRaw' ed3 →
      (ed3.mem (H3, ext3) envRaw' ⋆ R_e) m3 →
      v2ObsEnvMetaMatch ed3 lkenv
  obtain ⟨hRt, hE, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hE with ⟨_, _, _, hGeq, _, hNormZ, _, _, hLoose, _, hStruct, hInst, _, _, _, _, _, _, _, _,
    hLctxTy, _, _, _, _, _, _⟩
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  rcases hSafe with ⟨_, _, _, hNoMv, _, hInfer, hTcChk, hSort, hDefEq, hMkLoc, hPos, _, _⟩
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hValApp : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := hPosHelp.2.2.2.2.2.1
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCtorOnFresh
  obtain ⟨RsS, hSS1, hSS2⟩ := v2Obs_array64_split_idx seen (st + 1584#64) seen_n.toNat hSnLt cnmP
  have hAddrS : st + 1584#64 + seen_n * 8#64 =
      st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8) :=
    congrArg (st + 1584#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
  refine ⟨seen[seen_n.toNat]'hSnLt,
    LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
      cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
      cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
      array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
      cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
      cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl ⋆
      cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 140#64) isImp ⋆
      cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
      RsS ⋆ F,
    by rw [hAddrS]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
         v2CcExtraMem at hm; rw [hSS1] at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  let seen1 := seen.set seen_n.toNat cnmP
  have hSp1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))) :=
    v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h0 => by
      unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmx
      rw [hSS2] at hmx
      exact v2Obs_cell64_dom_eq (st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8))
        (seen[seen_n.toNat]'hSnLt) cnmP
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
          cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
          cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl ⋆
          cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 140#64) isImp ⋆
          cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
          RsS ⋆ F) mx (by fperm hmx) fun mx1 hmx1 =>
        h0 mx1 (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem; rw [hSS1]; fperm hmx1)
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) m1 :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp1,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
       hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by rw [hAddrS] at hm1
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
        rw [hSS2]; fperm hm1⟩
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp :=
    v2Obs_envTableAligned_of_leOn hPre.2.2.2.1 (LkHeapLeOn.refl _ H)
      (by have hEq : bagAdd ed.bag (bagAdd td.bag Rkeep) =
            bagAdd td.bag (bagAdd ed.bag Rkeep) := by funext q; simp only [bagAdd]; omega
          exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1)
      (by have hEq : bagAdd ed.bag (bagAdd td.bag Rkeep) =
            bagAdd td.bag (bagAdd ed.bag Rkeep) := by funext q; simp only [bagAdd]; omega
          exact hEq ▸ hPre1.2.2.2.2.2.2.2.2.1)
      (by unfold v2IndTcSliceMem at hm; fperm hm)
      (by have hm1' := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm1'; fperm hm1') hAl
  refine ⟨_, v2_cc_check_struct_step hStruct hPre1 hCtyL
    (heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hCtyR)
    fun sr m2 hPre2 => ?_, fun _ _ h => h⟩
  have hAl2 : V2IndObsEnvTableAligned m2 ed lkenvTmp :=
    v2Obs_envTableAligned_of_leOn hPre1.2.2.2.1 (LkHeapLeOn.refl _ H)
      (by have hEq : bagAdd ed.bag (bagAdd td.bag Rkeep) =
            bagAdd td.bag (bagAdd ed.bag Rkeep) := by funext q; simp only [bagAdd]; omega
          exact hEq ▸ hPre1.2.2.2.2.2.2.2.2.1)
      (by have hEq : bagAdd ed.bag (bagAdd td.bag Rkeep) =
            bagAdd td.bag (bagAdd ed.bag Rkeep) := by funext q; simp only [bagAdd]; omega
          exact hEq ▸ hPre2.2.2.2.2.2.2.2.2.1)
      (by have hm1' := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm1'; fperm hm1')
      (by have hm2' := hPre2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm2'; fperm hm2') hAl1
  have hEnd2 : ∀ rc', v2IndCheckCtorsEnd Γc st rt Q_qi rc' m2 := fun rc' =>
    lcq_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs
      hIndNm hIndNmR hAl2 hSlot hMeta hPre2
  dsimp only
  by_cases hsr : sr ≠ 0#32
  · rw [ite_eq_left hsr]; exact hEnd2 _
  · rw [ite_eq_right hsr]
    have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
    have hLh2 : LkLiveHeapInv rt H m2 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    refine v2Obs_call1_of_has hLoose (v2_expr_has_loose_bvars_spec hLh2 hCtyL fun lb => ?_)
    dsimp only
    by_cases hlb : lb ≠ 0#32
    · rw [ite_eq_left hlb]; exact hEnd2 13#32
    · rw [ite_eq_right hlb]
      refine v2Obs_call1_of_has hNoMv ⟨rt, H, c0.type, hLh2, hCtyL, fun nf _ => ?_⟩
      dsimp only
      by_cases hnf : nf ≠ 0#32
      · rw [ite_eq_left hnf]; exact hEnd2 nf
      · rw [ite_eq_right hnf]
        refine ⟨lparams, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm2
            fperm hm2, ?_⟩
        refine ⟨_, hTcChk (st, ctyP, lparams, ()) m2 _ _ ⟨envRaw, stRaw, lh, ln, te,
          H, ext, ed, td, lctxN, Rown, c0.type, lps, _, hPre2, hCtyL,
          heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
            hCtyR,
          hLpsL, heapReach_mono_roots (fun q hq => by
            simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hLpsR,
          fun chk te3 H3 ext3 td3 m3 hPost3 _ _ => ?_⟩, fun _ _ h => h⟩
        have hPre3 := v2Obs_tcPost_to_tcPre hPre2.1 hPre2.2.1 hPre2.2.2.1 hPost3
        have hLe23 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H3 := hPost3.1.2
        have hLe23_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
          hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega
        dsimp only
        by_cases hchk0 : chk = 0#64
        · rw [ite_eq_left hchk0]
          have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨te3, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3, ?_⟩
          have hPre3' := v2_pos_tcPre_rebag (R2 := Rown) (fun q => by
            simp only [hchk0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega) hPre3
          have hAl3 := v2Obs_al_of_tcPre hPre2 hPre3'
            (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hAl2
          have hSlot3 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre2.2.2.2.1
            hPre3'.2.2.2.2.2.2.2.2.1.1.1 hLe23 hSlot
          exact lcq_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
            hIndAbs (liveNameIn_mono_on hLe23_k (heapClosed_reach H _) hIndNmR hIndNm)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe23_k
              (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
            hAl3 hSlot3 hMeta hPre3'
        · rw [ite_eq_right hchk0]
          exact lcq_ctorOnFresh_afterChk hTag hGet hInc hDec hLctxTy hDefEq hInst hInfer hSort
            hGeq hNormZ hPos hMkLoc hValApp hst192 hnpLe hniLe hparL htaL hngB hchk0 hPfx hIndNm
            hIndNmR hIc hIcR hRl hRlR hCtyL hCtyR hParF hPre.2.2.2.2.2.2.2.1 hLe23 hPre3
            fun rc2 teF ngF ta2 HG extF tdF mG hta2 hngF hLe2G hPreG =>
              hNext rc2 teF ngF ta2 HG extF tdF mG hta2 hngF hLe2G
                (v2Obs_al_of_tcPre hPre2 hPreG (hLe2G.anti fun _ => heapReach_mono_roots
                  fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl2)
                (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre2.2.2.2.1
                  hPreG.2.2.2.2.2.2.2.2.1.1.1 hLe2G hSlot) hPreG

private theorem lcq_checkCtorsLoop_walk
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
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx nindices lparams origTy ctors
      rl rn : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par lctxN : List (BitVec 64)} {ed : LkDecodeEnvData} {Rrest : Bag}
    {pfxNm : LkName} {uRes : LkLevel} {F : Mem 64 → Prop}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
    let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
    let Q_qi : Post [i32] := fun r m3 => r.1 = 0#32 →
      ∀ envRaw' H3 ext3 ed3 R_c R_e,
        (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 →
        sfSafeEnvInv (H3, ext3) envRaw' ed3 →
        (ed3.mem (H3, ext3) envRaw' ⋆ R_e) m3 →
        v2ObsEnvMetaMatch ed3 lkenv
    ∀ (k : Nat) (rem : List LkConstructor) (cs seen_n ngIdx : BitVec 64) (rc te : BitVec 32)
      (ta seen : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (m : Mem 64),
      rem.length ≤ k → seen_n.toNat + rem.length ≤ 64 →
      ta.length = 32 → seen.length = 64 →
      ngIdx.toNat + rem.length * 16640 ≤ 0xFFFFFFFF →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) rem cs →
      HeapReach H (rcSupp Rkeep) cs →
      (∀ j (_hj : j < seen_n.toNat) (hl : j < seen.length),
        ∃ nm, LiveNameIn H (seen[j]'hl) nm ∧ HeapReach H (rcSupp Rkeep) (seen[j]'hl)) →
      LiveLpsIn H lparams lps → HeapReach H (rcSupp Rkeep) lparams →
      LiveNameIn H ngPfx pfxNm → LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) → HeapReach H (rcSupp Rkeep) ic →
      LiveLevelIn H rl uRes → HeapReach H (rcSupp Rkeep) rl →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) → HeapReach H (rcSupp Rkeep) rn →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
        ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
          HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      V2IndObsEnvTableAligned m ed lkenvTmp → v2ObsEnvSlotsMatch H ed lkenvTmp →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      v2IndCheckCtorsLoop Γc st rt (v2IndCheckCtorsEnd Γc st rt Q_qi) k cs seen_n rc m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  let Q_qi : Post [i32] := fun r m3 => r.1 = 0#32 →
    ∀ envRaw' H3 ext3 ed3 R_c R_e,
      (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 →
      sfSafeEnvInv (H3, ext3) envRaw' ed3 →
      (ed3.mem (H3, ext3) envRaw' ⋆ R_e) m3 →
      v2ObsEnvMetaMatch ed3 lkenv
  obtain ⟨hRt, hE, hDC, hET⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, hIsSc, hTag, hGet, hInc, hDec, _, _, _, hNEq, _, _, _, _, _, _, _, _, _, _⟩
  rcases hE with ⟨_, _, _, hGeq, _, hNormZ, _, _, hLoose, _, hStruct, hInst, _, _, _, _, _, _, _, _,
    hLctxTy, _, _, _, _, _, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCtorNm, hCtorTy, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  rcases hSafe with ⟨_, _, _, hNoMv, _, hInfer, hTcChk, hSort, hDefEq, hMkLoc, hPos, _, _⟩
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hValApp : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := hPosHelp.2.2.2.2.2.1
  have hEnvCont := hET.1
  dsimp only
  intro k; induction k with
  | zero =>
    intro rem cs seen_n ngIdx rc te ta seen H ext td m hk _ _ _ _ hCsL _ _ _ _ _ hIndNm hIndNmR
      _ _ _ _ _ _ _ hAl hSlot hPre
    have hNil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    subst hNil; have hCs1 : cs = 1#64 := hCsL; subst hCs1
    unfold v2IndCheckCtorsLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 1#32 ∧ mx = m) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc mx ⟨hsc, hmx⟩ => ?_
    cases hsc; cases hmx
    exact ⟨Or.inl (by decide), lcq_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
      hSemA hIndAbs hIndNm hIndNmR hAl hSlot hMeta hPre⟩
  | succ k ih =>
    intro rem cs seen_n ngIdx rc te ta seen H ext td m hk hSum htaL hseenL hngB hCsL hCsR hSeenLive
      hLpsL hLpsR hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hRn hRnR hParF hAl hSlot hPre
    have hEnd0 : ∀ rc', v2IndCheckCtorsEnd Γc st rt Q_qi rc' m := fun rc' =>
      lcq_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs hIndNm
        hIndNmR hAl hSlot hMeta hPre
    unfold v2IndCheckCtorsLoop
    cases rem with
    | nil =>
      have hCs1 : cs = 1#64 := hCsL; subst hCs1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 1#32 ∧ mx = m) hIsSc
        (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
            exact ⟨rfl, rfl⟩)) fun sc mx ⟨hsc, hmx⟩ => ?_
      cases hsc; cases hmx; rw [ite_eq_right (fun h => absurd h.1 (by decide))]; exact hEnd0 rc
    | cons c0 restC =>
      rcases hCsL with ⟨c0P, tlP, hcCons, ⟨cnmP, ctyP, hcCtor, hCnmL, hCtyL⟩, hTlL⟩
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 0#32 ∧ mx = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [hcCons.2.1]; exact ⟨rfl, rfl⟩))
        fun sc mx ⟨hsc, hmx⟩ => ?_
      cases hsc; cases hmx
      by_cases hrc0 : rc = 0#32
      · subst hrc0; rw [ite_eq_left ⟨rfl, rfl⟩]
        have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
        have hLh : LkLiveHeapInv rt H m :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have ⟨eC0, _, _, hGetC0⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by simp)
        have ⟨eTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
        have ⟨eCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by simp) (by
          simp)
        have ⟨eCty, _, hGetCty, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by simp) (by
          simp)
        have hCnmR : HeapReach H (rcSupp Rkeep) cnmP :=
          TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eCnm
        have hCtyR : HeapReach H (rcSupp Rkeep) ctyP :=
          TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eCty
        have hTlR : HeapReach H (rcSupp Rkeep) tlP := TwoZoneReach.step hCsR eTl
        refine v2Obs_call1_of_has hGet (hGetC0 (by decide) m hLh _ _ ?_)
        refine v2Obs_call1_of_has hCtorNm (hGetCnm m hLh _ _ ?_)
        refine v2Obs_call1_of_has hCtorTy (hGetCty m hLh _ _ ?_)
        dsimp only; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hFDupEq : v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F) =
            (cell64 (st + 8#64) pool ⋆ array64 (st + 1584#64) seen ⋆
              (cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
               cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
               cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
               array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
               cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 112#64) rl ⋆ cell64 (st + 128#64) rn ⋆
               cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
               cell (t := i32) (st + 156#64) hasLE ⋆ F)) := by
          funext mx; apply propext; unfold v2IndPosExtraMem v2CcExtraMem
          constructor <;> intro h <;> fperm h
        refine ⟨seen_n.toNat, lcq_dupLoop_walk hNEq hseenL (by simp at hSum; omega) hSeenLive hCnmL
          hCnmR (hFDupEq ▸ hPre) (fun drc => ?_) seen_n.toNat 0#64 (by simp) (Nat.zero_le _)⟩
        unfold v2IndCtorAfterDup
        by_cases hdrc : drc ≠ 0#32
        · rw [ite_eq_left hdrc]; exact hEnd0 drc
        · rw [ite_eq_right hdrc]
          refine ⟨pool, _, by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
            ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩⟩
          have hInvE : v2HeapInv H (bagAdd ed.bag (bagAdd td.bag Rkeep)) := by
            have hEq : bagAdd ed.bag (bagAdd td.bag Rkeep) = bagAdd td.bag (bagAdd ed.bag Rkeep) :=
              by funext q; simp only [bagAdd]; omega
            exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
          refine v2Obs_call1_of_has hEnvCont ⟨rt, H, ext, bagAdd td.bag Rkeep, c0.name, ed, _,
            hPre.2.2.2.1, hCnmL,
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnmR,
            hInvE, by unfold v2IndTcSliceMem at hm; fperm hm, fun ec => ?_⟩
          dsimp only
          by_cases hec : ec ≠ 0#32
          · rw [ite_eq_left hec]; exact hEnd0 2#32
          · rw [ite_eq_right hec]
            refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                                fperm hm,
              ⟨rn, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
                         fperm hm, ?_⟩⟩
            refine ⟨_, v2_cc_name_eq_step hNEq hPre hCnmL
              (heapReach_mono_roots (fun q hq => by
                simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega) hCnmR) hRn
              (heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hRnR)
              ?_, fun _ _ h => h⟩
            dsimp only
            by_cases heqr : c0.name = LkName.str lkIt.name "rec".toUTF8.toList
            · rw [ite_eq_left heqr]; rw [ite_eq_left (by decide)]; exact hEnd0 2#32
            · rw [ite_eq_right heqr]; rw [ite_eq_right (by decide)]
              have hSnLt : seen_n.toNat < seen.length := by simp at hSum; omega
              have hSn1 : (seen_n + 1#64).toNat = seen_n.toNat + 1 := by
                rw [BitVec.toNat_add]
                simp [Nat.mod_eq_of_lt (by omega : seen_n.toNat + 1 < 2 ^ 64)]
              let seen1 := seen.set seen_n.toNat cnmP
              have hSeen1L : seen1.length = 64 := by simp [seen1, hseenL]
              exact lcq_ctorOnFresh_walk (cs := cs) (cnmP := cnmP) deps api hL2Sub ro hL1Le hB128
                hL1Wf hSemM hSemA hIndAbs hMeta hst192 hnpLe hniLe hparL htaL hseenL hSnLt
                (by simp at hngB; omega) hLpsL hLpsR hPfx hIndNm hIndNmR hIc hIcR hRl hRlR
                hCtyL hCtyR hParF hAl hSlot hPre
                fun rc2 teF ngF ta2 HG extF tdF mG hta2 hngF hLe2G hAlG hSlotG hPreG => by
                  have hLe2G_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H HG :=
                    hLe2G.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega
                  have hLift2G : ∀ p, HeapReach H (rcSupp Rkeep) p →
                      HeapReach HG (rcSupp Rkeep) p := fun p hp =>
                    heapReach_mono_leOn_sub (heapClosed_reach H _) hLe2G_k
                      (fun _ hq => TwoZoneReach.root hq) p hp
                  have hLhR2 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) lh :=
                    fun _ => TwoZoneReach.root (by
                      have hne := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
                      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
                      simp only [bagSingle, ↓reduceIte]; omega)
                  have hmG := hPreG.2.2.2.2.2.2.2.2.2.2.2
                  have hLhG : LkLiveHeapInv rt HG mG :=
                    lkTwoZoneExt_to_liveHeapInv (by fperm hmG)
                      hPreG.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                  have hcConsG := lkTwoZoneCtor_monoOn hLe2G_k.to_lkHeapMonoOn hCsR hcCons
                  have ⟨_, _, _, hGetTlG⟩ :=
                    v2_ctor_obj_cell64 (rt := rt) hcConsG (k := 1) (by simp) (by simp)
                  refine v2Obs_call1_of_has hGet (hGetTlG (by decide) mG hLhG _ _ ?_)
                  exact ih restC tlP (seen_n + 1#64) ngF rc2 teF ta2 seen1 HG extF tdF mG
                    (by simp at hk; omega) (by simp at hSum; rw [hSn1]; omega) hta2 hSeen1L
                    (by simp at hngB ⊢; omega)
                    (v2Obs_listRealizes_monoOn_s1
                      (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
                      hLe2G_k (heapClosed_reach H _)
                      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe2G_k
                        (heapClosed_reach H _) hq) hTlR hTlL)
                    (hLift2G tlP hTlR)
                    (fun j hj hl => by
                      rw [hSn1] at hj
                      by_cases hje : j = seen_n.toNat
                      · subst hje; simp only [seen1, List.getElem_set_self]
                        exact ⟨c0.name, liveNameIn_mono_on hLe2G_k (heapClosed_reach H _)
                          hCnmR hCnmL, hLift2G cnmP hCnmR⟩
                      · simp only [seen1, List.getElem_set_ne (Ne.symm hje)]
                        obtain ⟨nm, hL, hR⟩ := hSeenLive j (by omega)
                          (by simp [seen1] at hl; exact hl)
                        exact ⟨nm, liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) hR hL,
                          hLift2G _ hR⟩)
                    (liveLpsIn_mono_on hLe2G_k (heapClosed_reach H _) hLpsR hLpsL)
                    (hLift2G lparams hLpsR)
                    (liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) (TwoZoneReach.root (by
                      have hne := v2_pos_liveName_ne_zero hPfx
                      simp only [Rkeep, Rown, rcSupp, bagAdd, v2BagOfOptPtr]
                      rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
                    (liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) hIndNmR hIndNm)
                    (hLift2G indName hIndNmR)
                    (liveExprIn_mono_on hLe2G_k (heapClosed_reach H _) hIcR hIc)
                    (hLift2G ic hIcR)
                    (liveLevelIn_mono_on hLe2G_k (heapClosed_reach H _) hRlR hRl)
                    (hLift2G rl hRlR)
                    (liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) hRnR hRn)
                    (hLift2G rn hRnR)
                    (fun j hj hjl => let ⟨fid, hpL, hpIn, hpR⟩ := hParF j hj hjl
                      ⟨fid, liveExprIn_mono_on hLe2G_k (heapClosed_reach H _) hpR hpL,
                        v2FvarInLctx_mono hLe2G hPre.2.2.2.2.2.2.2.1 hLhR2 hpIn, hLift2G _ hpR⟩)
                    hAlG hSlotG hPreG
      · rw [ite_eq_right (fun h => hrc0 h.2)]; exact hEnd0 rc

/-! ## 3. Public Stage-3 `v2LiveCore_stage3_qiBit_of_canon` -/

public section


/-- **Compiled Stage-3 (`lk_v2_ind_check_ctors`) `quot_init`/`trust_level` Preservation
(`v2LiveCore_stage3_qiBit_of_canon`):**
proves directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` starting from
`V2IndObsWireSt2` that whenever `lk_v2_ind_check_ctors` returns `0#32`, `v2ObsEnvMetaMatch ed3
lkenv` holds on the resulting environment `ed3`! -/
theorem v2LiveCore_stage3_qiBit_of_canon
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
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool} {m2 : Mem 64}
    (hSt2 : V2IndObsWireSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2
      (fun r m3 => r.1 = 0#32 →
        ∀ envRaw H3 ext3 ed3 R_c R_e,
          (cell64 (st + 16#64) envRaw ⋆ R_c) m3 →
          sfSafeEnvInv (H3, ext3) envRaw ed3 →
          (ed3.mem (H3, ext3) envRaw ⋆ R_e) m3 →
          v2ObsEnvMetaMatch ed3 lkenv)
      (fun _ _ _ _ => False) := by
  have hSpec := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.2.2.2.1
  obtain ⟨hRt, _, hDC, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, _, _, hInc, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCval, hAxVal, _, _, _, _, _,
    _, _, hCiAx, _, _, _⟩
  refine hSpec (st, ()) m2 _ _ ?_
  obtain ⟨hFull2, _, hData2, _⟩ := hSt2
  rcases hFull2 with ⟨_, hIndAbs, _, _, envRaw, stRaw, lparams, nparams, indType, indName, origTy,
    ctors, nctors, h⟩
  rcases h with ⟨ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', h⟩
  rcases h with ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta, h⟩
  rcases h with ⟨seen0, added0, idx0, min0, H2, ext1, envData, td1, lctxN', pfxNm, uRes, parFids,
    _, rest, F, h⟩
  rcases h with ⟨hst192, _, _, hnpLe, _, hncEq, hncLe, _, hniLe, hparL, h⟩
  rcases h with ⟨htaL, hseen0L, _, _, _, hngLe, hFidsL, _, _, _, h⟩
  rcases h with ⟨hLps2, hLpsR2, _, _, hIndNm2, hIndNmR2, hOrig2, hOrigR2, hCtors2, hCtorsR2, h⟩
  rcases h with ⟨hPfx2, hRnNe, hRn2, _, _, _, hRl2, hRlR2, _, hIcNe, hIc2, hParFv2, _, _, _, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hPre2, hAl2, _⟩
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl')
    (bagAdd (v2BagOfArrPrefix nparams.toNat par')
      (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
        (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  have hRownEq : bagAdd (v2BagOfOptPtr ngPfx) Rrest =
      bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest) := by
    funext q; simp only [Rrest, v2CtOwnedBag, bagAdd]; omega
  have hRkeepEq : Rkeep = bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)) := by
    simp only [Rkeep, hRownEq]
  let Fcc := cell64 (st + 96#64) lv' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
    cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
    cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
    array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added0 ⋆ v2ObsRecScratchMem st F
  have hPreCc : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m2 := by
    rw [hRownEq]
    have hEq := @v2Obs_st2_to_ccExtra_eq st lparams origTy lv' rl' rn' ctors nctors indType
      elimLvl' nparams isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' idx0 min0 added0 seen0 F
    exact hEq ▸ hPre2
  have hm2 := hPreCc.2.2.2.2.2.2.2.2.2.2.2
  have ⟨hSlot2, _, _, hMeta2, _⟩ :=
    hData2 envRaw stRaw lh' H2 ext1 envData td1 lctxN' _ _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm2; fperm hm2)
    (lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPreCc.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1)
    hPreCc.2.2.2.1 hPreCc.2.2.2.2.2.2.2.1
    (by unfold v2IndTcSliceMem at hm2; fperm hm2) (by unfold v2IndTcSliceMem at hm2; fperm hm2)
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm2
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps2).1
  have hOrigNe : origTy ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hOrig2).1
  have hLpsRk : HeapReach H2 (rcSupp Rkeep) lparams := hRkeepEq ▸ hLpsR2
  have hIndNmRk : HeapReach H2 (rcSupp Rkeep) indName := hRkeepEq ▸ hIndNmR2
  have hOrigRk : HeapReach H2 (rcSupp Rkeep) origTy := hRkeepEq ▸ hOrigR2
  have hCtorsRk : HeapReach H2 (rcSupp Rkeep) ctors := hRkeepEq ▸ hCtorsR2
  have hRlRk : HeapReach H2 (rcSupp Rkeep) rl' := hRkeepEq ▸ hRlR2
  have hRnRk : HeapReach H2 (rcSupp Rkeep) rn' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRnNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hIcRk : HeapReach H2 (rcSupp Rkeep) ic' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hIcNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hParRk : ∀ j (hj : j < nparams.toNat) (hjl : j < par'.length),
      HeapReach H2 (rcSupp Rkeep) (par'[j]'hjl) := fun j hj hjl => by
    obtain ⟨hfv, _⟩ := hParFv2 j hj hjl (by omega)
    have hne : par'[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hfv).1
    have hpos := lcq_bagOfArrPrefix_pos hj hjl hne
    exact TwoZoneReach.root (by simp only [Rkeep, Rrest, rcSupp, bagAdd]; omega)
  unfold v2IndCheckCtorsSpec; dsimp only
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2,
    ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2, ?_⟩⟩
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPreCc (v2_liveName_liveObj hIndNm2)
    (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmRk)))
    fun mA hLeA hPreA => ?_, fun _ _ h => h⟩
  let HA := H2.incAtN indName 1
  have hmA := hPreA.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨lparams, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmA; fperm hmA, ?_⟩
  have hLpsA := liveLpsIn_mono_on hLeA (heapClosed_reach H2 _)
    (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsRk)
    hLps2
  have hLpsRA : HeapReach HA (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLeA (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq => by
          simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsRk))
  refine ⟨_, v2_pos_inc_step hInc hLpsNe hPreA (v2_liveLps_liveObj hLpsA).2 (Or.inr (Or.inr hLpsRA))
    fun mB hLeAB hPreB => ?_, fun _ _ h => h⟩
  let HB := HA.incAtN lparams 1
  have hLe2B : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HB :=
    LkHeapLeOn.trans (hLeA.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (hLeAB.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _)
          (hLeA.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe2B_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 HB :=
    hLe2B.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hmB := hPreB.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨origTy, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmB; fperm hmB, ?_⟩
  have hOrigB := liveExprIn_mono_on hLe2B_k (heapClosed_reach H2 _) hOrigRk hOrig2
  have hOrigRB : HeapReach HB (rcSupp (bagAdd td1.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr indName)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2B_k (fun _ hq => TwoZoneReach.root hq)
        origTy hOrigRk)
  refine ⟨_, v2_pos_inc_step hInc hOrigNe hPreB (liveExprIn_liveObjAtH hOrigB)
    (Or.inr (Or.inr hOrigRB)) fun mC hLeBC hPreC => ?_, fun _ _ h => h⟩
  let HC := HB.incAtN origTy 1
  have hLe2C : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HC :=
    LkHeapLeOn.trans hLe2B (hLeBC.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2B (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hLe2C_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 HC :=
    hLe2C.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hPreC' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName)
    (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr origTy)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) (fun q => by simp only [bagAdd]; omega) hPreC
  have hmC := hPreC'.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmC; fperm hmC,
    ⟨lparams, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmC; fperm hmC,
    ⟨origTy, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmC; fperm hmC,
    ?_⟩⟩⟩
  refine ⟨_, v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hPreC'
    (liveNameIn_mono_on hLe2C_k (heapClosed_reach H2 _) hIndNmRk hIndNm2)
    (liveLpsIn_mono_on hLe2C_k (heapClosed_reach H2 _) hLpsRk hLps2)
    (liveExprIn_mono_on hLe2C_k (heapClosed_reach H2 _) hOrigRk hOrig2)
    fun cval H4 m4 hLeC4 hcval hPre4 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hcv0 : cval = 0#64
  · rw [ite_eq_left hcv0]; exact fun h0 => absurd h0 (by decide)
  · rw [ite_eq_right hcv0]
    refine ⟨_, v2_cc_ax_val_mk_step hAxVal hcv0 hPre4 (hcval hcv0)
      fun aval H5 m5 hLe45 haval hPre5 => ?_, fun _ _ h => h⟩
    dsimp only
    by_cases hav0 : aval = 0#64
    · rw [ite_eq_left hav0]; exact fun h0 => absurd h0 (by decide)
    · rw [ite_eq_right hav0]
      refine ⟨_, v2_cc_cinfo_mk_ax_step hCiAx hav0 hPre5 (haval hav0)
        fun aci H6 m6 hLe56 haci hPre6 => ?_, fun _ _ h => h⟩
      dsimp only
      by_cases haci0 : aci = 0#64
      · rw [ite_eq_left haci0]; exact fun h0 => absurd h0 (by decide)
      · rw [ite_eq_right haci0]
        have hLeC6 : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd envData.bag Rkeep))) HC H6 :=
          LkHeapLeOn.trans (hLeC4.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (LkHeapLeOn.trans (hLe45.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach HC _)
                  (hLeC4.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                  (fun _ hq => TwoZoneReach.root hq) p hp))
              (hLe56.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach HC _)
                  (LkHeapLeOn.trans (hLeC4.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                    (hLe45.anti fun p' hp' => heapReach_mono_roots
                      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                      (heapReach_mono_leOn_sub (heapClosed_reach HC _)
                        (hLeC4.anti fun _ => heapReach_mono_roots fun q hq => by
                          simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                        (fun _ hq => TwoZoneReach.root hq) p' hp')))
                  (fun _ hq => TwoZoneReach.root hq) p hp)))
        have hLe26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 H6 :=
          LkHeapLeOn.trans hLe2C (hLeC6.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2C
              (fun _ hq => TwoZoneReach.root hq) p hp)
        have hAl6 := v2Obs_al_of_tcPre hPreCc hPre6
          (hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl2
        have hSlot6 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPreCc.2.2.2.1
          hPre6.2.2.2.2.2.2.2.2.1.1.1 hLe26 hSlot2
        have hm6 := hPre6.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨pool, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm6; fperm hm6,
          ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm6; fperm hm6, ?_⟩⟩
        let RnonEnv6 := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        let Fadd6 := td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
            (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
              (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))
        have hInv6S : v2HeapInv H6 (bagAdd envData.bag RnonEnv6) := by
          have hEq : bagAdd envData.bag RnonEnv6 = bagAdd td1.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr aci)
                (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) := by
            funext q; simp only [RnonEnv6, bagAdd]; omega
          exact hEq ▸ hPre6.2.2.2.2.2.2.2.2.1
        have hSp6Add : v2EnvExtSplit ext1 envRaw envData Fadd6 :=
          v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit (H := H6) hPre6.2.2.2.2.2.2.2.2.2.1)
            fun _ hq mx hmx => hq mx (by dsimp only [Fadd6] at hmx; fperm hmx)
        refine v2Call1_mono (v2ObsWire_envAddConst_of_canon (pool := pool) deps api hL2Sub ro hL1Le
          hB128 hPre6.1 hPre6.2.2.2.1 hPre6.2.2.2.2.2.1 (fun _ h => by cases h) (haci haci0)
          (TwoZoneReach.root (by
            simp only [RnonEnv6, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right haci0]
            simp only [bagSingle, ↓reduceIte]; omega)) hInv6S hSp6Add
          (by unfold v2IndTcSliceMem at hm6; dsimp only [Fadd6]; fperm hm6) hAl6 hSlot6)
          fun arc m7 ⟨H7, ext7, ed7, hSub67, hExtKeep7, hExtNew7, hEnv7, hAr7, hInv7, hFr7,
            hm7, hAddOk⟩ => ?_
        have hInv7D : v2HeapInv H7 (rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci) := by
          have hEq : rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci =
              bagAdd ed7.bag RnonEnv6 := by
            funext q; simp only [RnonEnv6, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right haci0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv7
        refine ⟨_, hDec (rt, aci, ()) m7 _ _ (v2HeapInv_dec hFr7 hInv7D (by fperm hm7)
          fun _ H8 m8 hle78 _ hInv8 hm8 => ?_), fun _ _ h => h⟩
        by_cases harc : arc ≠ 0#32
        · rw [ite_eq_left harc]; exact fun h0 => by by_cases h1 : arc = 1#32 <;> simp [h1] at h0
        · rw [ite_eq_right harc]
          obtain ⟨_, hAl7, hSlot7, hQi7, hTl7⟩ := hAddOk (Classical.not_not.mp harc)
          have hMeta7 : v2ObsEnvMetaMatch ed7 lkenv :=
            ⟨by rw [hQi7]; exact hMeta2.1, by rw [hTl7]; exact hMeta2.2⟩
          have hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag Rkeep))) H6 H8 :=
            LkHeapLeOn.trans (hSub67.anti fun _ _ => trivial)
              (hle78.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H6 _) (hSub67.anti fun _ _ => trivial)
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          have hLe28 : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H8 :=
            LkHeapLeOn.trans (hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (hLe68.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H2 _)
                  (hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          have hPre8 := lcq_mkPre8 hPre6 hExtKeep7 hExtNew7 hEnv7 hAr7 hLe68 hle78 hInv8
            (by dsimp only [Fadd6] at hm8; fperm hm8)
          have hAl8 : V2IndObsEnvTableAligned m8 ed7
              (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) :=
            v2Obs_envTableAligned_of_leOn hEnv7
              (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              hInv7 (by have hEq : bagAdd ed7.bag (bagAdd td1.bag Rkeep) =
                          bagAdd td1.bag (bagAdd ed7.bag Rkeep) := by
                          funext q; simp only [bagAdd]; omega
                        exact hEq ▸ hInv8)
              hm7 (by have hm8' := hPre8.2.2.2.2.2.2.2.2.2.2.2
                      unfold v2IndTcSliceMem at hm8'; fperm hm8') hAl7
          have hSlot8 := v2Obs_envSlotsMatch_mono (R := bagAdd td1.bag Rkeep) hEnv7 hInv8.1.1
            (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hSlot7
          have hLift8 : ∀ p, HeapReach H2 (rcSupp Rkeep) p → HeapReach H8 (rcSupp Rkeep) p :=
            fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
              (fun _ hq => TwoZoneReach.root hq) p hp
          have hLhR2 : lh' ≠ 1#64 → HeapReach H2 (rcSupp Rkeep) lh' := fun _ =>
            TwoZoneReach.root (by
              have hne := (v2_pos_lctx_live_info hPreCc.2.2.2.2.2.2.2.1).1
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)
          have hm8 := hPre8.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨ctors, _, by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm8
              fperm hm8,
            ⟨lkIt.ctors.length, lcq_checkCtorsLoop_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
              hSemA hIndAbs hMeta7 hst192 hnpLe hniLe hparL lkIt.ctors.length lkIt.ctors ctors
              0#64 ngIdx' 0#32 tmpErr' ta seen0 H8 ext7 td1 m8 (Nat.le_refl _) (by simp; omega)
              htaL hseen0L (by omega)
              (v2Obs_listRealizes_monoOn_s1
                (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
                hLe28 (heapClosed_reach H2 _)
                (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe28 (heapClosed_reach H2 _) hq)
                hCtorsRk hCtors2)
              (hLift8 ctors hCtorsRk) (fun _ h => by simp at h)
              (liveLpsIn_mono_on hLe28 (heapClosed_reach H2 _) hLpsRk hLps2) (hLift8 lparams hLpsRk)
              (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) (TwoZoneReach.root (by
                have hne := v2_pos_liveName_ne_zero hPfx2
                simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
                simp only [bagSingle, ↓reduceIte]; omega)) hPfx2)
              (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hIndNmRk hIndNm2)
              (hLift8 indName hIndNmRk)
              (liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) hIcRk hIc2) (hLift8 ic' hIcRk)
              (liveLevelIn_mono_on hLe28 (heapClosed_reach H2 _) hRlRk hRl2) (hLift8 rl' hRlRk)
              (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hRnRk hRn2) (hLift8 rn' hRnRk)
              (fun j hj hjl => let ⟨hL, hIn⟩ := hParFv2 j hj hjl (by omega)
                ⟨parFids[j]'(by omega),
                  liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) (hParRk j hj hjl) hL,
                  v2FvarInLctx_mono hLe28 hPreCc.2.2.2.2.2.2.2.1 hLhR2 hIn,
                  hLift8 _ (hParRk j hj hjl)⟩)
              hAl8 hSlot8 hPre8⟩⟩


end

#assert_std3 v2LiveCore_envErase_qiBit_of_canon
#assert_std3 v2LiveCore_stage3_qiBit_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage3Qi
