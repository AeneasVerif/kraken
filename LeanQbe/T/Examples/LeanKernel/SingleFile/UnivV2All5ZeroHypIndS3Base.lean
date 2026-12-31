/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Zero-Hyp Inductive Fusion — Shard 2e1: Stage-3 Inner Walk Helpers
  (`SingleFile/UnivV2All5ZeroHypIndS3Base`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Pure-data inner Stage-3 steppers for `lk_v2_ind_check_ctors` (ZERO `v2IndTcEng`, ZERO
`tdPfxNm ≠ lkKernelFreshName`!):
1. **`zs3_dupLoop_walk`**: walks `v2IndCtorDupLoop`, proving `drc = 0#32 → ∀ j < seen_n,
   cNm ≠ prev[j]`.
2. **`zs3_fieldUniv_walk`**: walks `v2IndCtorFieldUniv` (read-only on `ed`/`td`).
3. **`zs3_tele_ver_walk`**: walks `v2IndCtorTeleLoop` via `v2ObsWire_tc*_ver_of_canon` +
   `v2All5ZeroHyp_checkPositivity_ver_of_canon`, proving `rc = 0#32 → td'.envVer` preserved.
4. **`zs3_afterTele_ver`**: walks `v2IndCtorAfterTele`, restoring `(sh, sn)` + `td.envVer`.
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2All5ZeroHypIndS3Base leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS3Base

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgName
open Env.Spec Env.ProofsEnv
open TypeChecker.EngineWpState
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundCtors
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsWireTcVer (v2ObsWire_tcIsDefEq_ver_of_canon v2ObsWire_tcInfer_ver_of_canon
  v2ObsWire_tcEnsureSort_ver_of_canon)
open UnivV2All5ZeroHypIndS1Base UnivV2All5ZeroHypIndS2
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Duplicate-Ctor Loop (`zs3_dupLoop_walk`) & Field-Universe Check (`zs3_fieldUniv_walk`) -/

public section

/-- Walk `v2IndCtorDupLoop`, proving `drc = 0#32 → ∀ j < seen_n, cNm ≠ seenNms[j]`! -/
theorem zs3_dupLoop_walk {Γc : Env} {st rt pool envRaw stRaw lh ln seen_n cnm : BitVec 64}
    {te : BitVec 32} {seen : List (BitVec 64)} {seenNms : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rown : Bag} {cNm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {onDone : BitVec 32 → Mem 64 → Prop}
    (hNEq : Γc.Has "lk_name_eq" lkNameEqSpec)
    (hSeenL : seen.length = 64) (hSnLe : seen_n.toNat ≤ 64) (hNmsL : seenNms.length = seen_n.toNat)
    (hSeenLive : ∀ j (_hj : j < seen_n.toNat) (hl : j < seen.length) (hn : j < seenNms.length),
      LiveNameIn H (seen[j]'hl) (seenNms[j]'hn) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) (seen[j]'hl))
    (hCnm : LiveNameIn H cnm cNm)
    (hCnmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) cnm)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (cell64 (st + 8#64) pool ⋆ array64 (st + 1584#64) seen ⋆ F) m)
    (hDone : ∀ rc, (rc = 0#32 → ∀ j (hj : j < seenNms.length), seenNms[j]'hj ≠ cNm) → onDone rc m) :
    ∀ (k : Nat) (sj : BitVec 64), seen_n.toNat - sj.toNat ≤ k → sj.toNat ≤ seen_n.toNat →
      (∀ j (_hj : j < sj.toNat) (hn : j < seenNms.length), seenNms[j]'hn ≠ cNm) →
      v2IndCtorDupLoop Γc st seen_n cnm onDone k sj m := by
  intro k; induction k with
  | zero =>
    intro sj hk hle hPrev
    have heq : sj.toNat = seen_n.toNat := by omega
    exact ⟨by simp [BitVec.ult, heq], hDone 0#32 fun _ j hj => hPrev j (by omega) hj⟩
  | succ k ih =>
    intro sj hk hle hPrev
    unfold v2IndCtorDupLoop
    by_cases hlt : sj.ult seen_n = true
    · rw [ite_eq_left hlt]
      have hltN : sj.toNat < seen_n.toNat := by simpa [BitVec.ult] using hlt
      have hjl : sj.toNat < seen.length := by omega
      have hjn : sj.toNat < seenNms.length := by omega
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
      obtain ⟨hNmj, hNmjR⟩ := hSeenLive sj.toNat hltN hjl hjn
      refine ⟨_, v2_cc_name_eq_step hNEq hPre hNmj
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hNmjR)
        hCnm (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hCnmR) ?_, fun _ _ h => h⟩
      dsimp only
      by_cases heq : seenNms[sj.toNat]'hjn = cNm
      · rw [ite_eq_left heq, ite_eq_left (by decide)]
        exact hDone 13#32 (fun h0 => absurd h0 (by decide))
      · rw [ite_eq_right heq, ite_eq_right (by decide)]
        have hs1 : (sj + 1#64).toNat = sj.toNat + 1 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : sj.toNat + 1 < 2 ^ 64)]
        exact ih (sj + 1#64) (by rw [hs1]; omega) (by rw [hs1]; omega) fun j hj hn => by
          by_cases hjs : j < sj.toNat
          · exact hPrev j hjs hn
          · have hje : j = sj.toNat := by omega
            subst hje; exact heq
    · rw [ite_eq_right hlt]
      have heq : sj.toNat = seen_n.toNat := by
        have hnot : ¬ (sj.toNat < seen_n.toNat) := by simpa [BitVec.ult] using hlt
        omega
      exact hDone 0#32 fun _ j hj => hPrev j (by omega) hj

/-- Walk `v2IndCtorFieldUniv` (read-only on `ed`/`td`, preserving `td.envVer`!). -/
theorem zs3_fieldUniv_walk {Γc : Env}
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
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hDsNe, bagSingle, ↓reduceIte]
        omega))
        eDsl
    have hRlRa : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) Rown))))) rl :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hRlR
    refine ⟨_, v2_cc_level_is_geq_step hGeq hPre hRl hRlRa hDsl.1 hDslR
      fun geq H1 m1 hLe1 _ hPre1 => ?_, fun _ _ h => h⟩
    have hLe1_e : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) Rown))))) H H1 :=
      hLe1.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                             omega
    have hDecErr : ∀ rc mX (hP : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed td lctxN
        (bagAdd (v2BagOfOptPtr ds) Rown) _ mX), rc ≠ 0#32 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) (fun _ => onErr rc) mX :=
      fun rc mX hP hrc => ⟨_, v2_pos_dec_extra_step hDec hDsNe hP fun _ H2 m2 hLe12 hPre2 =>
        hErr rc H2 m2 hrc (LkHeapLeOn.trans (hLe1_e.anti fun _ =>
          heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (hLe12.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe1_e.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (fun _ hq => TwoZoneReach.root hq) p hp))) hPre2, fun _ _ h => h⟩
    dsimp only
    by_cases hg2 : geq = 2#32
    · rw [ite_eq_left hg2]; exact hDecErr 15#32 m1 hPre1 (by decide)
    rw [ite_eq_right hg2]
    by_cases hg0 : geq = 0#32
    · rw [ite_eq_left hg0]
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
          have hRlR1 := heapReach_mono_leOn_sub (heapClosed_reach H _) hLe1
            (fun _ hq => TwoZoneReach.root hq) rl hRlRa
          refine ⟨_, v2_cc_level_unary_step hNormZ hPre1 hRl1 hRlR1 fun z0 m2 _ hPre2 => ?_,
            fun _ _ h => h⟩
          dsimp only
          by_cases hz2 : z0 = 2#32
          · rw [ite_eq_left hz2]; exact hDecErr 15#32 m2 hPre2 (by decide)
          rw [ite_eq_right hz2]
          by_cases hz0 : z0 = 0#32
          · rw [ite_eq_left hz0]; exact hDecErr 13#32 m2 hPre2 (by decide)
          rw [ite_eq_right hz0]; exact hOk H1 m2 hLe1_e hPre2
        · rw [ite_eq_right hp0]; rw [ite_eq_left rfl]
          exact hDecErr 13#32 m1 hPre1 (by decide)
      · rw [ite_eq_right hle0]; rw [ite_eq_left rfl]
        exact hDecErr 13#32 m1 hPre1 (by decide)
    · rw [ite_eq_right hg0]; exact hOk H1 m1 hLe1_e hPre1
  · rw [ite_eq_right himp]; exact hOk H m (LkHeapLeOn.refl _ H) hPre

/-! ## 2. Stage-3 Telescope (`zs3_tele_ver_walk`) & After-Telescope (`zs3_afterTele_ver`) -/

private theorem zs3_tele_param_ver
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
    {st rt pool envRaw stRaw sh ln nparams indName indConst ngPfx ng nindices lparams origTy
      ctors rl rn cur i domP : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN0 : List (BitVec 64)} {H0 H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo} {ngCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {onNext : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hnpLe : nparams.toNat ≤ 16) (hparL : par.length = 16) (htaL : ta.length = 32)
    (hiLtP : i.toNat < nparams.toNat) (hngLe : ng.toNat ≤ ngCap)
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
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hDone : ∀ (cur' i' lh' ln' ng' : BitVec 64) (rc' te' : BitVec 32)
      (ta' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ng'.toNat ≤ ngCap → ng' = ng →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H' →
      (rc' = 0#32 → cur' ≠ 0#64 ∧ td'.envVer = lkTcEnvVerTag envRaw ed.ver) →
      (cur' ≠ 0#64 → ∃ curE, LiveExprIn H' cur' curE) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
        (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onDone cur' i' rc' m')
    (hNext : ∀ (nxt : BitVec 64) (te1 : BitVec 32) (H3 : LkHeapMap) (ext1 : AllocMap)
      (td1 : LkDecodeTcStateData) (nxtE : LkExpr) (m3 : Mem 64),
      nxt ≠ 0#64 → LiveExprIn H3 nxt nxtE → td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H3 →
      v2IndTcPre st rt pool envRaw stRaw sh ln te1 H3 ext1 ed td1 lctxN0
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3 →
      onNext nxt (i + 1#64) m3) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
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
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  obtain ⟨hRt, hE, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec := hRt.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hRt.2.2.2.2.2.2.1
  have hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec := hE.2.2.2.2.2.2.2.2.2.2.2.1
  have hLctxTy : Γc.Has "lk_lctx_get_type" UnivV2SimpleIndSafeL1.lkLctxGetTypeSpec :=
    hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Rkeep0E := bagAdd ed.bag Rkeep0
  have hLe0_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H :=
    hLe0.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
  have hil : i.toNat < par.length := by omega
  obtain ⟨fid, hFv0, hIn0, hParR0⟩ := hPar0 i.toNat hiLtP hil
  have hFvH : LiveExprIn H (par[i.toNat]'hil) (.fvar fid) :=
    liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hParR0 hFv0
  have hShR0 : sh ≠ 1#64 → HeapReach H0 (rcSupp Rkeep0E) sh := fun _ =>
    TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hLctx0).1
      simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
        ↓reduceIte]; omega)
  have hInH : v2FvarInLctx H lctxN0 fid := v2FvarInLctx_mono hLe0 hLctx0 hShR0 hIn0
  obtain ⟨Rs, hS1, _⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hil 0#64
  have hAddr : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
    congrArg (st + 272#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨par[i.toNat]'hil, _, by
    rw [hAddr]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; rw [hS1] at hm
    fperm hm, ?_⟩
  rcases hFvH with ⟨pnmP, hcFv, hPnmL⟩
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨_, _, _, hGetPnm⟩ := v2_ctor_obj_cell64 (rt := rt) hcFv (k := 0) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun pnm mx => pnm = pnmP ∧ mx = m) hGet
    (hGetPnm (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun pnm mx ⟨hpnmEq, hmxEq⟩ => ?_
  cases hpnmEq; cases hmxEq
  have hPnmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) pnmP := by
    have ⟨ePnm, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcFv (k := 0) (by simp) (by simp)
    exact TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
        simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq => TwoZoneReach.root hq)
        (par[i.toNat]'hil) hParR0)) ePnm
  refine ⟨_, v2_cc_lctx_get_type_step hLctxTy hPre hPnmL hPnmR hInH fun pty ptyE hPtyL hPtyR => ?_,
    fun _ _ h => h⟩
  have hDomR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) domP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega))
      eDom
  have hPtyRE : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) pty :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPtyR
  refine v2Call1_mono (v2ObsWire_tcIsDefEq_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hPre hDomL hDomR hPtyL hPtyRE) fun deq m3 ⟨te1, H1, ext1, td1, hPost1, hdeq01,
      hVer1⟩ => ?_
  have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
  have hPre1' : v2IndTcPre st rt pool envRaw stRaw sh ln te1 H1 ext1 ed td1 lctxN0
      (bagAdd (v2BagOfOptPtr cur) Rkeep0)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3 := by
    have hEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr cur) Rkeep0) =
        bagAdd (v2BagOfOptPtr cur) Rkeep0 := by
      funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
    exact hEq ▸ hPre1
  have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H1 :=
    LkHeapLeOn.trans hLe0 (hPost1.1.2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hm3 := hPre1'.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3, ?_⟩
  dsimp only
  have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
    liveExprIn_mono_on hPost1.1.2 (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega))
      hCurL0
  by_cases hte1 : te1 ≠ 0#32
  · rw [ite_eq_left hte1]
    exact hDone cur i sh ln ng te1 te1 ta lctxN0 H1 ext1 td1 m3 htaL hngLe rfl hLe01
      (fun h0 => absurd h0 hte1) (fun _ => ⟨_, hCurL1⟩) hPre1'
  rw [ite_eq_right hte1]
  by_cases hdeq0 : deq = 0#32
  · rw [ite_eq_left hdeq0]
    exact hDone cur i sh ln ng 13#32 te1 ta lctxN0 H1 ext1 td1 m3 htaL hngLe rfl hLe01
      (fun h0 => absurd h0 (by decide)) (fun _ => ⟨_, hCurL1⟩) hPre1'
  rw [ite_eq_right hdeq0]
  have hdeq1 : deq = 1#32 := (hdeq01).resolve_left hdeq0
  have hTd1Ver : td1.envVer = lkTcEnvVerTag envRaw ed.ver := hVer1 hdeq1
  rcases hCurL1 with ⟨_, _, bdP, hcCur1, _, _, hBdL1⟩
  have hLh1 : LkLiveHeapInv rt H1 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hPre1'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨eBd1, _, _, hGetBd1⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur1 (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd m4 => bd = bdP ∧ m4 = m3) hGet
    (hGetBd1 (by decide) m3 hLh1 _ _ ⟨rfl, rfl⟩)) fun bd m4 ⟨hbdEq, hm4Eq⟩ => ?_
  cases hbdEq; cases hm4Eq
  refine ⟨par[i.toNat]'hil,
    LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
      cell (t := i32) (st + 164#64) te1 ⋆ sfLocalCtxMem (st + 168#64) sh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
      cell64 (st + 216#64) nindices ⋆ Rs ⋆ array64 (st + 2096#64) ta ⋆
      v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F ⋆
      td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw,
    by rw [hAddr]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3
       rw [hS1] at hm3; fperm hm3, ?_⟩
  have hFv1 : LiveExprIn H1 (par[i.toNat]'hil) (.fvar fid) :=
    liveExprIn_mono_on (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) (heapClosed_reach H0 _)
      hParR0 hFv0
  have hBdR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) bdP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega))
      eBd1
  have hFvR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) (par[i.toNat]'hil) :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hq => TwoZoneReach.root hq)
        (par[i.toNat]'hil) (heapReach_mono_roots (fun q hq => by
          simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hParR0))
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun nxt m5 => ∃ H2,
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep0)))))) H1 H2 ∧
      v2HeapInv H2 (if nxt = 0#64 then bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep0)))
        else rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) nxt) ∧
      (nxt ≠ 0#64 → LiveExprIn H2 nxt (bdE.instantiatePure 0 [.fvar fid] false)) ∧
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw sh ln te1 H1 ext1 ed td1
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
           (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m5)
    hInst ⟨H1, ext1, _, bdE, .fvar fid, _, hPre1'.2.2.2.2.2.2.2.2.1, hPre1'.2.2.2.2.2.2.2.2.2.2.1,
      hBdL1, hBdR1, hFv1, hFvR1, hm3,
      fun nxt H2 m5 hle hInv2 hNL hm5 => ⟨H2, hle.anti (fun _ _ => trivial), hInv2, hNL, hm5⟩⟩)
    fun nxt m5 ⟨H2, hLe12, hInv2, hNxtL, hm5⟩ => ?_
  have hInv2' : v2HeapInv H2 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep0))))) := by
    by_cases hn0 : nxt = 0#64
    · subst hn0; rw [ite_eq_left rfl] at hInv2
      exact v2HeapInv_weaken (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                                          omega) hInv2
    · rw [ite_eq_right hn0] at hInv2
      have hEq : bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr
          cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep0)))) =
          rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr
            cur) Rkeep0)))) nxt := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hn0, bagSingle]
        by_cases hq : q = nxt <;> simp [hq] <;> omega
      exact hEq ▸ hInv2
  have hPre5 := v2Obs_tcPre_of_heapStep_s1 hPre1'
    (hLe12.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                             omega) hInv2' hm5
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre5 fun _ H3 m8 hLe23 hPre8 => ?_, fun _ _ h => h⟩
  have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H3 :=
    LkHeapLeOn.trans hLe01 (LkHeapLeOn.trans (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          p hp))
      (hLe23.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
          (hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hq => TwoZoneReach.root hq)
            p hp))))
  by_cases hn0 : nxt = 0#64
  · rw [ite_eq_left hn0]; subst hn0
    exact hDone 0#64 i sh ln ng 15#32 te1 ta lctxN0 H3 ext1 td1 m8 htaL hngLe rfl hLe03
      (fun h0 => absurd h0 (by decide)) (fun h0 => absurd rfl h0) hPre8
  rw [ite_eq_right hn0]
  have hNxt3 : LiveExprIn H3 nxt (bdE.instantiatePure 0 [.fvar fid] false) :=
    liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hn0, bagSingle, ↓reduceIte]; omega))
      (hNxtL hn0)
  exact hNext nxt te1 H3 ext1 td1 _ m8 hn0 hNxt3 hTd1Ver hLe03 hPre8

private theorem zs3b_le_trans_sub {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hR1 : ∀ q, rcSupp R3 q → rcSupp R1 q) (hR2 : ∀ q, rcSupp R3 q → rcSupp R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  let h12' := h12.anti fun _ => heapReach_mono_roots hR1
  LkHeapLeOn.trans h12' (h23.anti fun p hp => heapReach_mono_roots hR2
    (heapReach_mono_leOn_sub (heapClosed_reach H1 _) h12' (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem zs3_tele_afterPos_ver {Γc : Env}
    {st rt pool envRaw stRaw sh nparams indName indConst ngPfx nindices lparams origTy ctors rl rn
      cur i lh ln ng10 ng0 : BitVec 64} {te10 isImp hasPrj hasLE : BitVec 32}
    {par ta10 seen lctxN0 lctxN : List (BitVec 64)} {H0 H10 : LkHeapMap} {ext10 : AllocMap}
    {ed : LkDecodeEnvData} {td10 : LkDecodeTcStateData} {Rrest : Bag} {pfxNm un : LkName}
    {domE bdE : LkExpr} {bi : LkBinderInfo} {F : Mem 64 → Prop} {m10 : Mem 64} {ngCap : Nat}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {onNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64) →
      LkHeapMap → Mem 64 → Prop}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" UnivV2SimpleIndSafeStOps.lkV2IndMkLocalForSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hta10 : ta10.length = 32)
    (hng10 : ng10.toNat + 1 ≤ ngCap) (hngCap : ngCap ≤ 0xFFFFFFFF)
    (hNgGe10 : ng0.toNat ≤ ng10.toNat) (hCurNe : cur ≠ 0#64)
    (hSubN : ∀ p ∈ lctxN0, p ∈ lctxN) (hPfx10 : LiveNameIn H10 ngPfx pfxNm)
    (hCurL10 : LiveExprIn H10 cur (.forallE un domE bdE bi))
    (hLe010 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H10)
    (hPre10 : v2IndTcPre st rt pool envRaw stRaw lh ln te10 H10 ext10 ed td10 lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng10 nindices par ta10
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m10)
    (hDone : ∀ (cur' i' lh' ln' ng' : BitVec 64) (rc te : BitVec 32)
      (ta lctxN' : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (m : Mem 64),
      ta.length = 32 → ng'.toNat ≤ ngCap → ng0.toNat ≤ ng'.toNat →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H →
      (rc = 0#32 → cur' ≠ 0#64 ∧ td.envVer = lkTcEnvVerTag envRaw ed.ver) →
      (cur' ≠ 0#64 → ∃ curE, LiveExprIn H cur' curE) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      onDone cur' i' rc m)
    (hStep : ∀ (nxt lh11 ln11 ng11 : BitVec 64) (lctxN11 : List (BitVec 64)) (H14 : LkHeapMap)
      (fid11 : LkName) (m15 : Mem 64),
      ng11.toNat ≤ ng10.toNat + 1 → ng0.toNat ≤ ng11.toNat →
      (∀ p ∈ lctxN0, p ∈ lctxN11) → nxt ≠ 0#64 →
      LiveExprIn H14 nxt (bdE.instantiatePure 0 [.fvar fid11] false) →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H14 →
      v2IndTcPre st rt pool envRaw stRaw lh11 ln11 te10 H14 ext10 ed td10 lctxN11
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng11 nindices par ta10
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m15 →
      onNext nxt lh11 ln11 ng11 (i + 1#64) lctxN11 H14 m15) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun fv m11 =>
      if fv = 0#64 then onDone cur i 15#32 m11
      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m12 =>
        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, fv, ()) (fun nxt m13 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, fv, ()) (fun _ m14 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m15 =>
              if nxt = 0#64 then onDone 0#64 i 15#32 m15
              else ∃ lh11 ln11 ng11 lctxN11 H14,
                onNext nxt lh11 ln11 ng11 (i + 1#64) lctxN11 H14 m15)
            m14) m13) m12) m11) m10 := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Rkeep0E := bagAdd ed.bag Rkeep0
  have hm10 := hPre10.2.2.2.2.2.2.2.2.2.2.2
  let Rmk10 : Bag := bagAdd td10.bag (bagAdd ed.bag
    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest)))
  let Fmk10 : Mem 64 → Prop := td10.mem (H10, ext10) stRaw rt pool envRaw ⋆
    ed.mem (H10, ext10) envRaw ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te10 ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
    cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta10 ⋆
    v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun fv m11 => ∃ lh11 ln11 ng11 H11 lctxN11,
      LkHeapLeOn (HeapReach H10 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
        ngPfx) Rmk10)))) H10 H11 ∧
      (ng11 = ng10 ∨ ng11 = ng10 + 1#64) ∧ LiveLctxChainMemSafe H11 lctxN11 lh11 ∧
      v2HeapInv H11 (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh11)
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk10))) ∧
      (fv ≠ 0#64 → ∃ fid, LiveExprIn H11 fv (.fvar fid) ∧ lctxN11 = lh11 :: lctxN) ∧
      (LkTwoZoneExtInv rt H11 LkPersistMap.empty ext10 ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh11 ln11 pool ⋆
       sfNameGenMem (st + 192#64) ngPfx ng11 ⋆ Fmk10) m11)
    hMkLoc ⟨rt, lh, ln, pool, ngPfx, ng10, H10, ext10, Rmk10, lctxN, pfxNm, un, domE, bdE,
      bi, Fmk10, hPre10.2.2.1, hNgNe, by omega, hPre10.2.2.2.2.2.2.2.1, hPfx10, hCurL10,
      TwoZoneReach.root (by simp only [Rmk10, rcSupp, bagAdd, v2BagOfOptPtr,
        ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega),
      v2HeapInv_weaken (fun q => by simp only [Rmk10, bagAdd]; omega)
        hPre10.2.2.2.2.2.2.2.2.1,
      fun q c hq mx hmx => hPre10.2.2.2.2.2.2.2.2.2.2.1 q c hq mx
        (by dsimp only [Fmk10] at hmx
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx),
      by dsimp only [Fmk10]
         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm10; fperm hm10,
      fun fv H11 lh11 ln11 ng11 lctxN11 m11 a1 a2 a3 a4 a5 a6 =>
        ⟨lh11, ln11, ng11, H11, lctxN11, a1, a2, a3, a4,
          (fun hne => let ⟨fid, _, hfv, hEq, _⟩ := a5.2 hne; ⟨fid, hfv, hEq⟩), a6⟩⟩)
    fun fv m11 ⟨lh11, ln11, ng11, H11, lctxN11, hLe1011, hNg11, hLc11, hInv11, hfvNe,
      hm11⟩ => ?_
  have hLe1011All : LkHeapLeOn (HeapReach H10 (rcSupp (bagAdd td10.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep0)))))) H10 H11 :=
    hLe1011.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rmk10, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega
  have hLe011 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H11 :=
    zs3b_le_trans_sub hLe010 hLe1011All (fun _ h => h)
      (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
  let Fsp11 := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64)
    te10 ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta10 ⋆
    v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  have hSp11 : v2ExtFramedSplit ext10 0#64 stRaw envRaw ed td10
      (v2IndTcOuterMem st rt pool envRaw stRaw lh11 ln11 te10
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng11 nindices par ta10
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) :=
    v2Obs_extSplit_dom_eq hPre10.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh11
        (F := cell64 (st + 168#64 + 8#64) ln11 ⋆ cell64 (st + 192#64 + 8#64) ng11 ⋆ Fsp11)
        mx (by dsimp only [Fsp11]; unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem
                 sfNameGenMem at hmx; fperm hmx) fun mA hmA =>
      v2Obs_cell64_dom_eq (st + 168#64 + 8#64) ln ln11
        (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 192#64 + 8#64) ng11 ⋆ Fsp11) mA
        (by fperm hmA) fun mB hmB =>
      v2Obs_cell64_dom_eq (st + 192#64 + 8#64) ng10 ng11
        (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 168#64 + 8#64) ln ⋆ Fsp11) mB
        (by fperm hmB) fun mC hmC =>
        hq mC (by dsimp only [Fsp11] at hmC; unfold v2IndTcOuterMem v2IndPosExtraMem
                    sfLocalCtxMem sfNameGenMem; fperm hmC)
  have hNg11Le : ng11.toNat ≤ ng10.toNat + 1 := by
    rcases hNg11 with rfl | rfl; omega; rw [BitVec.toNat_add]; simp; omega
  have hCurL11 : LiveExprIn H11 cur (.forallE un domE bdE bi) :=
    liveExprIn_mono_on hLe1011All (heapClosed_reach H10 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
      omega)) hCurL10
  have hNg11Ge : ng0.toNat ≤ ng11.toNat := by
    rcases hNg11 with rfl | rfl
    · exact hNgGe10
    · rw [BitVec.toNat_add]; simp; omega
  by_cases hfv0 : fv = 0#64
  · rw [ite_eq_left hfv0]; subst hfv0
    have hInv11' : v2HeapInv H11 (bagAdd td10.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr
        lh11) (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) :=
      v2HeapInv_weaken (fun q => by
        simp only [Rmk10, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv11
    have hPre11 := UnivV2All5ZeroHypIndS1.zs1_tcPre_of_mkLoc hPre10
      (hLe1011All.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hLc11 hInv11' hSp11
      (by dsimp only [Fmk10] at hm11; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm11)
    exact hDone cur i lh11 ln11 ng11 15#32 te10 ta10 lctxN11 H11 ext10 td10 m11 hta10
      (by omega) hNg11Ge hLe011 (fun h0 => absurd h0 (by decide)) (fun _ => ⟨_, hCurL11⟩)
      hPre11
  rw [ite_eq_right hfv0]
  obtain ⟨fid11, hFvL11, hLcN11Eq⟩ := hfvNe hfv0
  let Rmk11 := bagAdd td10.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh11)
    (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr cur) Rkeep0))))
  have hInv11' : v2HeapInv H11 Rmk11 :=
    v2HeapInv_weaken (fun q => by simp only [Rmk11, Rmk10, Rkeep0, bagAdd]; omega) hInv11
  have hPre11 := UnivV2All5ZeroHypIndS1.zs1_tcPre_of_mkLoc hPre10
    (hLe1011All.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hLc11 hInv11' hSp11
    (by dsimp only [Fmk10] at hm11; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm11)
  rcases hCurL11 with ⟨_, _, bdP11, hcCur11, _, _, hBdL11⟩
  have hLh11 : LkLiveHeapInv rt H11 m11 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm11) hInv11'.1.2.2.2.2.2.1
  have ⟨eBd11, _, _, hGetBd11⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur11 (k := 2)
    (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd m12 => bd = bdP11 ∧ m12 = m11) hGet
    (hGetBd11 (by decide) m11 hLh11 _ _ ⟨rfl, rfl⟩)) fun bd m12 ⟨hbdEq, hm12Eq⟩ => ?_
  cases hbdEq; cases hm12Eq
  have hBdR11 : HeapReach H11 (rcSupp Rmk11) bdP11 :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [Rmk11, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
      omega)) eBd11
  have hFvR11 : HeapReach H11 (rcSupp Rmk11) fv :=
    TwoZoneReach.root (by
      simp only [Rmk11, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hfv0, bagSingle, ↓reduceIte]
      omega)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun nxt m13 => ∃ H12,
      LkHeapLeOn (HeapReach H11 (rcSupp Rmk11)) H11 H12 ∧
      v2HeapInv H12 (if nxt = 0#64 then Rmk11 else rcAdd1 Rmk11 nxt) ∧
      (nxt ≠ 0#64 → LiveExprIn H12 nxt (bdE.instantiatePure 0 [.fvar fid11] false)) ∧
      (LkTwoZoneExtInv rt H12 LkPersistMap.empty ext10 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh11 ln11 te10 H11 ext10 ed td10
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng11 nindices par ta10
           (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m13)
    hInst ⟨H11, ext10, _, bdE, .fvar fid11, _, hInv11', hPre11.2.2.2.2.2.2.2.2.2.2.1,
      hBdL11, hBdR11, hFvL11, hFvR11, hPre11.2.2.2.2.2.2.2.2.2.2.2,
      fun nxt H12 m13 hle hInv12 hNL hm13 =>
        ⟨H12, hle.anti (fun _ _ => trivial), hInv12, hNL, hm13⟩⟩)
    fun nxt m13 ⟨H12, hLe1112, hInv12, hNxtL, hm13⟩ => ?_
  have hInv12' : v2HeapInv H12 (bagAdd td10.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh11)
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr nxt) Rkeep0)))))) := by
    by_cases hn0 : nxt = 0#64
    · subst hn0; rw [ite_eq_left rfl] at hInv12
      exact v2HeapInv_weaken (fun q => by
        simp only [Rmk11, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv12
    · rw [ite_eq_right hn0] at hInv12
      have hEq : bagAdd td10.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh11) (bagAdd
          (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt)
            Rkeep0))))) = rcAdd1 Rmk11 nxt := by
        funext q; simp only [Rmk11, rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hn0, bagSingle]
        by_cases hq : q = nxt <;> simp [hq] <;> omega
      exact hEq ▸ hInv12
  have hPre12 := v2Obs_tcPre_of_heapStep_s1 hPre11
    (hLe1112.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rmk11, rcSupp, bagAdd] at hq ⊢; omega) hInv12' hm13
  refine ⟨_, v2_pos_dec_extra_step hDec hfv0 hPre12 fun _ H13 m14 hLe1213 hPre13 => ?_,
    fun _ _ h => h⟩
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre13 fun _ H14 m15 hLe1314 hPre14 => ?_,
    fun _ _ h => h⟩
  have hLe1113 := zs3b_le_trans_sub (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh11) Rkeep0))
    hLe1112 hLe1213
    (fun q hq => by simp only [Rmk11, rcSupp, bagAdd] at hq ⊢; omega)
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe1114 : LkHeapLeOn (HeapReach H11 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh11)
      Rkeep0)))) H11 H14 :=
    zs3b_le_trans_sub hLe1113 hLe1314 (fun _ h => h)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe014 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H14 :=
    zs3b_le_trans_sub hLe011 hLe1114 (fun _ h => h)
      (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
  by_cases hn0 : nxt = 0#64
  · rw [ite_eq_left hn0]; subst hn0
    exact hDone 0#64 i lh11 ln11 ng11 15#32 te10 ta10 lctxN11 H14 ext10 td10 m15 hta10
      (by omega) hNg11Ge hLe014 (fun h0 => absurd h0 (by decide)) (fun h0 => absurd rfl h0)
      hPre14
  rw [ite_eq_right hn0]
  have hLe1214Nxt : LkHeapLeOn (HeapReach H12 (rcSupp (bagAdd (v2BagOfOptPtr nxt) bagEmpty)))
      H12 H14 :=
    zs3b_le_trans_sub hLe1213 hLe1314
      (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
      (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
  have hNxt14 : LiveExprIn H14 nxt (bdE.instantiatePure 0 [.fvar fid11] false) :=
    liveExprIn_mono_on hLe1214Nxt (heapClosed_reach H12 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hn0, bagSingle, bagEmpty,
        ↓reduceIte]; omega)) (hNxtL hn0)
  have hSubN14 : ∀ p ∈ lctxN0, p ∈ lctxN11 := fun p hp => by
    rw [hLcN11Eq]; exact List.mem_cons_of_mem _ (hSubN p hp)
  exact ⟨lh11, ln11, ng11, lctxN11, H14,
    hStep nxt lh11 ln11 ng11 lctxN11 H14 fid11 m15 hNg11Le hNg11Ge hSubN14 hn0 hNxt14
      hLe014 hPre14⟩

/-- Walk `v2IndCtorTeleLoop` using `v2ObsWire_tc{IsDefEq,Infer,EnsureSort}_ver_of_canon` +
`v2All5ZeroHyp_checkPositivity_ver_of_canon`, preserving `td'.envVer`! -/
theorem zs3_tele_ver_walk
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
    {st rt pool envRaw stRaw sh nparams indName indConst ngPfx nindices lparams origTy ctors rl rn :
      BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par seen lctxN0 : List (BitVec 64)} {ed : LkDecodeEnvData} {Rrest : Bag}
    {indNm pfxNm : LkName} {indConstE : LkExpr} {uRes : LkLevel}
    {F : Mem 64 → Prop} {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (H0 : LkHeapMap)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName indNm)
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
    {ng0 : BitVec 64} {ngCap : Nat} (hngCap : ngCap ≤ 0xFFFFFFFF)
    (hDone : ∀ (cur i lh ln ng : BitVec 64) (rc te : BitVec 32)
      (ta lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (m : Mem 64),
      ta.length = 32 → ng.toNat ≤ ngCap → ng0.toNat ≤ ng.toNat →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H0 H →
      (rc = 0#32 → cur ≠ 0#64 ∧ td.envVer = lkTcEnvVerTag envRaw ed.ver) →
      (cur ≠ 0#64 → ∃ curE, LiveExprIn H cur curE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      onDone cur i rc m) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
    ∀ (k : Nat) (cur i lh ln ng : BitVec 64) (te : BitVec 32)
      (ta lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (curE : LkExpr) (m : Mem 64),
      nparams.toNat + 65 - i.toNat ≤ k → i.toNat ≤ nparams.toNat + 64 →
      ta.length = 32 → ng.toNat + (64 - (i.toNat - nparams.toNat)) * 257 ≤ ngCap →
      ng0.toNat ≤ ng.toNat →
      (i.toNat < nparams.toNat → lh = sh ∧ lctxN = lctxN0) →
      (∀ p ∈ lctxN0, p ∈ lctxN) →
      td.envVer = lkTcEnvVerTag envRaw ed.ver →
      cur ≠ 0#64 → LiveExprIn H cur curE →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag Rkeep0))) H0 H →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep0)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      v2IndCtorTeleLoop Γc st rt onDone k cur i m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Rkeep0 := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Rkeep0E := bagAdd ed.bag Rkeep0
  obtain ⟨hRt, hE, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, hTag, hGet, _, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hE with ⟨_, _, _, hGeq, _, hNormZ, _, _, _, _, _, hInst, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _⟩
  have hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" UnivV2SimpleIndSafeStOps.lkV2IndMkLocalForSpec :=
    (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2.2.2.2.2.2.2.1
  have hPfxNe : ngPfx ≠ 0#64 := v2_pos_liveName_ne_zero hPfx0
  have hShR0 : sh ≠ 1#64 → HeapReach H0 (rcSupp Rkeep0E) sh := fun _ =>
    TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hLctx0).1
      simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
        ↓reduceIte]; omega)
  dsimp only
  intro k; induction k with
  | zero =>
    intro cur i _ _ _ _ _ _ _ _ _ _ _ _ hk hiLe
    omega
  | succ k ih =>
    intro cur i lh ln ng te ta lctxN H ext td curE m hk hiLe htaL hngB hNgGe hParLctx hSubN hTdVer
      hCurNe hCurL hLe0 hPre
    have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv
      (by have h := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm h) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    unfold v2IndCtorTeleLoop
    refine v2Call1_mono (v2Obs_obj_tag_liveExpr hTag hLh hCurL) fun tag m1 ⟨hm1Eq, htag⟩ => ?_
    cases hm1Eq
    by_cases htg7 : tag = 7#32
    · rw [ite_eq_left htg7]
      obtain ⟨un, domE, bdE, bi, hEqPi⟩ := htag.mp htg7; subst hEqPi
      have hCurL0 := hCurL
      rcases hCurL with ⟨_, domP, bdP, hcCur, _, hDomL, hBdL⟩
      have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 1) (by simp) (by simp)
      unfold v2IndCtorTeleStep
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun dom m2 => dom = domP ∧ m2 = m) hGet
        (hGetDom (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun dom m2 ⟨hdomEq, hm2Eq⟩ => ?_
      cases hdomEq; cases hm2Eq
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                             fperm hm, ?_⟩
      dsimp only
      by_cases hiUlt : i.ult nparams = true
      · rw [ite_eq_left hiUlt]
        have hiLtP : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hiUlt
        obtain ⟨hLhEq, hLcEq⟩ := hParLctx hiLtP
        subst lh; subst lctxN
        have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have hkNext : nparams.toNat + 65 - (i + 1#64).toNat ≤ k := by rw [hi1Nat]; omega
        have hiLeNext : (i + 1#64).toNat ≤ nparams.toNat + 64 := by rw [hi1Nat]; omega
        have hSub0 : i.toNat - nparams.toNat = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hiLtP)
        have hSub1 : (i + 1#64).toNat - nparams.toNat = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hNgNext : ng.toNat + (64 - ((i + 1#64).toNat - nparams.toNat)) * 257 ≤ ngCap := by
          rw [hSub1, ← hSub0]; exact hngB
        exact zs3_tele_param_ver
          (onNext := fun nxt i' m' => v2IndCtorTeleLoop Γc st rt onDone k nxt i' m')
          deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hnpLe hparL
          htaL hiLtP (by omega) hCurNe hCurL0 hDomL eDom hPar0 hLctx0 hLe0 hPre
          (fun cur' i' lh' ln' ng' rc' te' ta' lctxN' H' ext' td' m' hta' hng' hngEq hle' hrc' hcur'
            hpre' =>
            hDone cur' i' lh' ln' ng' rc' te' ta' lctxN' H' ext' td' m' hta' hng'
              (hngEq ▸ hNgGe) hle' hrc' hcur' hpre')
          (fun nxt te1 H3 ext1 td1 nxtE m3 hnx0 hNxt3 hVer3 hLe03 hPre3 =>
            ih nxt (i + 1#64) sh ln ng te1 ta lctxN0 H3 ext1 td1 nxtE m3 hkNext hiLeNext
              htaL hNgNext hNgGe (fun _ => ⟨rfl, rfl⟩) (fun _ h => h) hVer3 hnx0 hNxt3 hLe03
              hPre3)
      · rw [ite_eq_right hiUlt]
        have hiGeP : nparams.toNat ≤ i.toNat := by
          have hnot : ¬ (i.toNat < nparams.toNat) := by simpa [BitVec.ult] using hiUlt
          omega
        refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                               fperm hm, ?_⟩
        dsimp only
        have hSubNat : (i - nparams).toNat = i.toNat - nparams.toNat := by
          rw [BitVec.toNat_sub_of_le (by exact hiGeP)]
        by_cases hSubLt : (i - nparams).ult 64#64 = true
        · rw [ite_eq_right (by rw [hSubLt]; decide)]
          have hSub64 : i.toNat - nparams.toNat < 64 := by
            simpa [BitVec.ult, hSubNat] using hSubLt
          have hDomR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) domP :=
            TwoZoneReach.step (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
              omega)) eDom
          refine v2Call1_mono (v2ObsWire_tcInfer_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf
            hSemM hSemA hPre hDomL hDomR) fun dty m5 ⟨te5, H5, ext5, td5, hPost5, hdty0,
              hdtyNe⟩ => ?_
          have hPre5 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost5
          have hLe05 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H5 :=
            LkHeapLeOn.trans hLe0 (hPost5.1.2.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
                (fun _ hq => TwoZoneReach.root hq) p hp))
          have hCurL5 : LiveExprIn H5 cur (.forallE un domE bdE bi) :=
            liveExprIn_mono_on hPost5.1.2 (heapClosed_reach H _) (TwoZoneReach.root (by
              simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
              omega)) hCurL0
          by_cases hd0 : dty = 0#64
          · rw [ite_eq_left hd0]; subst hd0
            have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
            refine ⟨te5, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5, ?_⟩
            have hPre5' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep0) (fun q => by
              simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre5
            exact hDone cur i lh ln ng te5 te5 ta lctxN H5 ext5 td5 m5 htaL (by omega) hNgGe hLe05
              (fun h0 => absurd h0 (hdty0 rfl)) (fun _ => ⟨_, hCurL5⟩) hPre5'
          rw [ite_eq_right hd0]
          obtain ⟨_, _, dtyE, hDtyL5⟩ := hdtyNe hd0
          have hDtyR5 : HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) dty :=
            TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hd0, bagSingle, ↓reduceIte]
              omega)
          refine v2Call1_mono (v2ObsWire_tcEnsureSort_ver_of_canon deps api hL2Sub ro hL1Le hB128
            hL1Wf hSemM hSemA hPre5 hDtyL5 hDtyR5) fun ds m6 ⟨te6, H6, ext6, td6, hPost6, hds0,
              hdsNe⟩ => ?_
          have hPre6 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost6
          have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr dty)
            (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep0)))
            (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre6
          refine ⟨_, v2_pos_dec_extra_step hDec hd0 hPre6Sw fun _ H7 m7 hLe67 hPre7 => ?_,
            fun _ _ h => h⟩
          have hLe57 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) H5 H7 :=
            zs3b_le_trans_sub hPost6.1.2 hLe67
              (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          have hLe07 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H7 :=
            zs3b_le_trans_sub hLe05 hLe57 (fun _ h => h)
              (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          have hCurL7 : LiveExprIn H7 cur (.forallE un domE bdE bi) :=
            liveExprIn_mono_on hLe57 (heapClosed_reach H5 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
              omega)) hCurL5
          by_cases hds : ds = 0#64
          · rw [ite_eq_left hds]; subst hds
            have hm7 := hPre7.2.2.2.2.2.2.2.2.2.2.2
            refine ⟨te6, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm7; fperm hm7, ?_⟩
            have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep0) (fun q => by
              simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre7
            exact hDone cur i lh ln ng te6 te6 ta lctxN H7 ext6 td6 m7 htaL (by omega) hNgGe hLe07
              (fun h0 => absurd h0 (hds0 rfl)) (fun _ => ⟨_, hCurL7⟩) hPre7'
          rw [ite_eq_right hds]
          obtain ⟨_, hTd6Ver, uDs, hDsL6⟩ := hdsNe hds
          have hDsL7 : LiveExprIn H7 ds (.sort uDs) :=
            liveExprIn_mono_on hLe67 (heapClosed_reach H6 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hds, bagSingle, ↓reduceIte]
              omega)) hDsL6
          have hRl7 : LiveLevelIn H7 rl uRes := liveLevelIn_mono_on hLe07 (heapClosed_reach H0 _)
            (heapReach_mono_roots (fun q hq => by
              simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hRlR0) hRl0
          have hRlR7 : HeapReach H7 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
              Rkeep0))) rl :=
            heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                (hLe07.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) rl hRlR0)
          have hPre7U : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H7 ext6 ed td6 lctxN
              (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep0))
              (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆
               cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
               cell (t := i32) (st + 156#64) hasLE ⋆
               (cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
                cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
                array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
                cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
                cell64 (st + 128#64) rn ⋆ array64 (st + 1584#64) seen ⋆ F)) m7 := by
            obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp7, _, hm7⟩ := hPre7
            have hEqF : ∀ mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te6
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mx ↔
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln te6
                  (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆
                   cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
                   cell (t := i32) (st + 156#64) hasLE ⋆
                   (cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
                    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
                    array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
                    cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
                    cell64 (st + 128#64) rn ⋆ array64 (st + 1584#64) seen ⋆ F)) mx := fun mx => by
              unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
              constructor <;> intro h <;> fperm h
            have hSp7' := v2Obs_extSplit_dom_eq hSp7 fun q mx hmx hq => hq mx ((hEqF mx).mpr hmx)
            exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp7',
              fun q c hq mx hmx => v2ExtFramed_of_split (H := H7) (rt := rt) (pool := pool) hSp7'
                q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
              by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm7
                 unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm7⟩
          refine zs3_fieldUniv_walk hGet hDec hGeq hNormZ hds hDsL7 hRl7 hRlR7 hPre7U ?_ ?_
          · -- `onOk`: `dec(ds)` → `check_positivity` → `mk_local_for` → `inst1` → `dec(cur)` → `ih`
            intro H8 m8 hLe78 hPre8U
            have hPre8 : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H8 ext6 ed td6 lctxN
                (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep0))
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m8 := by
              obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp8, _, hm8⟩ := hPre8U
              have hSp8' : v2ExtFramedSplit ext6 0#64 stRaw envRaw ed td6
                  (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te6
                    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
                      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) :=
                v2Obs_extSplit_dom_eq hSp8 fun q mx hmx hq => hq mx (by
                  unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmx
                  unfold v2IndTcOuterMem; fperm hmx)
              exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp8',
                fun q c hq mx hmx => v2ExtFramed_of_split (H := H8) (rt := rt) (pool := pool) hSp8'
                  q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
                by unfold v2IndTcSliceMem v2IndTcOuterMem at hm8
                   unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem; fperm hm8⟩
            unfold v2IndCtorAfterUniv
            refine ⟨_, v2_pos_dec_extra_step hDec hds hPre8 fun _ H9 m9 hLe89 hPre9 => ?_,
              fun _ _ h => h⟩
            have hLe79 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) H7 H9 :=
              zs3b_le_trans_sub hLe78 hLe89
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            have hLe09 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H9 :=
              zs3b_le_trans_sub hLe07 hLe79 (fun _ h => h)
                (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            have hCurL9 : LiveExprIn H9 cur (.forallE un domE bdE bi) :=
              liveExprIn_mono_on hLe79 (heapClosed_reach H7 _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
                  ↓reduceIte]
                omega)) hCurL7
            have hLeH7 := zs3b_le_trans_sub
              (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep0)))
              hPost5.1.2 hLe57
              (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            have hLeH9 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) H H9 :=
              zs3b_le_trans_sub hLeH7 hLe79 (fun _ h => h)
                (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            have hDomL9 := liveExprIn_mono_on hLeH9 (heapClosed_reach H _) hDomR hDomL
            have hDomR9 : HeapReach H9 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
                ngPfx) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest))))) domP := by
              have hEqB : bagAdd (v2BagOfOptPtr cur) Rkeep0 = bagAdd (v2BagOfOptPtr ngPfx)
                  (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest)) := by
                funext q; simp only [Rkeep0, bagAdd]; omega
              rw [← hEqB]
              exact heapReach_mono_leOn_sub (heapClosed_reach H _)
                (hLeH9.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) domP
                (TwoZoneReach.step (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
                    ↓reduceIte]; omega)) eDom)
            have hPre9P : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H9 ext6 ed td6 lctxN
                (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfOptPtr sh) Rrest)))
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m9 :=
              v2_pos_tcPre_rebag (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre9
            have hLift9 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
                HeapReach H9 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
                  (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest))))) p := fun p hp =>
              heapReach_mono_roots (fun q hq => by
                simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                  (hLe09.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                  (fun _ hq => TwoZoneReach.root hq) p hp)
            have hLhR_H : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rkeep0)))) lh := fun hne =>
              zs1_lctx_lhR hPre.2.2.2.2.2.2.2.1 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                omega) hne
            have hPar9 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
                ∃ fid, LiveExprIn H9 (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H9 lctxN fid ∧
                  HeapReach H9 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
                    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest)))))
                    (par[j]'hjl) := fun j hj hjl => by
              obtain ⟨fid, hFv0, hIn0, hPR0⟩ := hPar0 j hj hjl
              have hInH : v2FvarInLctx H lctxN fid := by
                obtain ⟨p, dp, np, hp, hR⟩ := v2FvarInLctx_mono hLe0 hLctx0 hShR0 hIn0
                exact ⟨p, dp, np, hSubN p hp, hR⟩
              exact ⟨fid, liveExprIn_mono_on (hLe09.anti fun _ =>
                  heapReach_mono_roots fun q hq => by
                    simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                  (heapClosed_reach H0 _) hPR0 hFv0,
                v2FvarInLctx_mono hLeH9 hPre.2.2.2.2.2.2.2.1 hLhR_H hInH, hLift9 _ hPR0⟩
            refine v2Call1_mono (v2All5ZeroHyp_checkPositivity_ver_of_canon deps api hL2Sub ro
              hL1Le hB128 hL1Wf hSemM hSemA hNgNe hnpLe hniLe hparL htaL (by omega)
              (liveNameIn_mono_on (hLe09.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) (heapClosed_reach H0 _)
                hIndNmR0 hIndNm0) (hLift9 _ hIndNmR0)
              (liveExprIn_mono_on (hLe09.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) (heapClosed_reach H0 _)
                hIndCR0 hIndC0) (hLift9 _ hIndCR0)
              (liveNameIn_mono_on (hLe09.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) (heapClosed_reach H0 _)
                (TwoZoneReach.root (R := rcSupp Rkeep0) (by
                  simp only [Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hPfxNe, bagSingle,
                    ↓reduceIte]; omega)) hPfx0)
              hPar9 hDomL9 hDomR9 hPre9P)
              fun prc m10 ⟨ng10, te10, ta10, H10, ext10, td10, hta10, hng10, hng10Ge, hLe910,
                hVer10,
                hPre10P⟩ => ?_
            have hPre10 : v2IndTcPre st rt pool envRaw stRaw lh ln te10 H10 ext10 ed td10 lctxN
                (bagAdd (v2BagOfOptPtr cur) Rkeep0)
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng10 nindices par ta10
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m10 :=
              v2_pos_tcPre_rebag (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre10P
            have hLe010 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H10 :=
              zs3b_le_trans_sub hLe09 hLe910 (fun _ h => h)
                (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            have hCurL10 : LiveExprIn H10 cur (.forallE un domE bdE bi) :=
              liveExprIn_mono_on hLe910 (heapClosed_reach H9 _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
                  ↓reduceIte]
                omega)) hCurL9
            by_cases hprc : prc ≠ 0#32
            · rw [ite_eq_left hprc]
              exact hDone cur i lh ln ng10 prc te10 ta10 lctxN H10 ext10 td10 m10 hta10
                (by omega) (Nat.le_trans hNgGe hng10Ge) hLe010 (fun h0 => absurd h0 hprc)
                (fun _ => ⟨_, hCurL10⟩) hPre10
            rw [ite_eq_right hprc]
            have hTd10Ver : td10.envVer = lkTcEnvVerTag envRaw ed.ver :=
              hVer10 (Classical.not_not.mp hprc)
            have hPfx10 : LiveNameIn H10 ngPfx pfxNm := liveNameIn_mono_on hLe010
              (heapClosed_reach H0 _) (TwoZoneReach.root (by
                simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hPfxNe,
                  bagSingle, ↓reduceIte]; omega)) hPfx0
            have hNg10Sub : ng10.toNat + 1 ≤ ngCap := by omega
            have hStepCall := zs3_tele_afterPos_ver (onNext := fun nxt _ _ _ i' _ _ m' =>
                v2IndCtorTeleLoop Γc st rt onDone k nxt i' m')
              hGet hDec hInst hMkLoc hNgNe hta10 hNg10Sub hngCap (Nat.le_trans hNgGe hng10Ge)
              hCurNe hSubN hPfx10 hCurL10 hLe010 hPre10 hDone
              (fun nxt lh11 ln11 ng11 lctxN11 H14 fid11 m15 hNg11Le hNg11Ge hSubN14 hn0 hNxt14
                  hLe014 hPre14 =>
                have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add]; simp; omega
                ih nxt (i + 1#64) lh11 ln11 ng11 te10 ta10 lctxN11 H14 ext10 td10 _ m15
                  (by omega) (by omega) hta10 (by omega) hNg11Ge (fun hlt => by omega) hSubN14
                  hTd10Ver hn0 hNxt14 hLe014 hPre14)
            refine v2Call1_mono hStepCall fun fv m11 h11 => ?_
            by_cases hfv0 : fv = 0#64
            · rw [ite_eq_left hfv0] at h11 ⊢; exact h11
            · rw [ite_eq_right hfv0] at h11 ⊢
              refine v2Call1_mono h11 fun bd m12 h12 =>
                v2Call1_mono h12 fun nxt m13 h13 =>
                v2Call_mono h13 fun _ m14 h14 =>
                v2Call_mono h14 fun _ m15 h15 => ?_
              by_cases hn0 : nxt = 0#64
              · rw [ite_eq_left hn0] at h15 ⊢; exact h15
              · rw [ite_eq_right hn0] at h15 ⊢
                obtain ⟨_, _, _, _, _, hLoop⟩ := h15; exact hLoop
          · -- `onErr`: `hDone` with `rc ≠ 0#32`
            intro rcE H8 m8 hrcE hLe78 ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp8, _, hm8⟩
            have hSp8' := v2Obs_extSplit_dom_eq (F2 := v2IndTcOuterMem st rt pool envRaw stRaw lh ln
                te6 (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) hSp8
              fun q mx hmx hq => hq mx (by
                unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmx
                unfold v2IndTcOuterMem; fperm hmx)
            have hPre8 : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H8 ext6 ed td6 lctxN
                (bagAdd (v2BagOfOptPtr cur) Rkeep0)
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m8 :=
              ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp8',
               fun q c hq mx hmx => v2ExtFramed_of_split (H := H8) (rt := rt) (pool := pool) hSp8'
                 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
               by unfold v2IndTcSliceMem v2IndTcOuterMem at hm8
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem; fperm hm8⟩
            have hLe08 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H8 :=
              zs3b_le_trans_sub hLe07 hLe78 (fun _ h => h)
                (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            have hCurL8 : LiveExprIn H8 cur (.forallE un domE bdE bi) :=
              liveExprIn_mono_on hLe78 (heapClosed_reach H7 _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
                  ↓reduceIte]
                omega)) hCurL7
            exact hDone cur i lh ln ng rcE te6 ta lctxN H8 ext6 td6 m8 htaL (by omega) hNgGe hLe08
              (fun h0 => absurd h0 hrcE) (fun _ => ⟨_, hCurL8⟩) hPre8
        · rw [ite_eq_left hSubLt]
          exact hDone cur i lh ln ng 13#32 te ta lctxN H ext td m htaL (by omega) hNgGe hLe0
            (fun h0 => absurd h0 (by decide)) (fun _ => ⟨_, hCurL0⟩) hPre
    · rw [ite_eq_right htg7]
      exact hDone cur i lh ln ng 0#32 te ta lctxN H ext td m htaL (by omega) hNgGe hLe0
        (fun _ => ⟨hCurNe, hTdVer⟩) (fun _ => ⟨_, hCurL⟩) hPre

/-- Walk `v2IndCtorAfterTele`, restoring `(sh, sn)` and preserving `td.envVer`! -/
theorem zs3_afterTele_ver {Γc : Env}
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
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hCont : ∀ (rcF : BitVec 32) (taF : List (BitVec 64)) (HF : LkHeapMap) (mF : Mem 64),
      taF.length = 32 → (rcF = 0#32 → rc0 = 0#32) →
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
      ta2.length = 32 → (rc2 = 0#32 → rc0 = 0#32) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep0)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 →
      (if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ =>
        v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2))))) m2
       else v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2)))) m2) := by
    intro rc2 ta2 m2 hta2 hRcImp hPre2
    have hRestLctx : ∀ (H3 : LkHeapMap) (m3 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H3 →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed td lctxN Rkeep0
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3 →
        v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2)))) m3 := by
      intro H3 m3 hLe03 hPre3
      have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
      have hm3Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ td.mem (H3, ext) stRaw rt pool envRaw ⋆
           ed.mem (H3, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
           cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
             (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m3 := by
        unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm3
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm3; fperm hm3
      let Frest3 := LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
        td.mem (H3, ext) stRaw rt pool envRaw ⋆ ed.mem (H3, ext) envRaw ⋆
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
      refine ⟨lh, cell64 (st + 176#64) ln ⋆ Frest3, by dsimp only [Frest3]; fperm hm3Sp,
        ⟨lh, cell64 (st + 176#64) ln ⋆ Frest3, by dsimp only [Frest3]; fperm hm3Sp, fun m3a hm3a =>
        ⟨ln, cell64 (st + 168#64) sh ⋆ Frest3, by fperm hm3a, fun m3b hm3b => ?_⟩⟩⟩
      have hSav3 : LiveLctxChainMemSafe H3 lctxN0 sh :=
        zs1_lctx_mono hLe03 (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢
                                            omega) hLctx0
      let FlcD := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
      have hPre3b : v2IndTcPre st rt pool envRaw stRaw sh sn te H3 ext ed td lctxN0
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3b := by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, hSp3, _, _⟩ := hPre3
        have hSp3b : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
            (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
                (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) :=
          v2Obs_extSplit_dom_eq hSp3 fun q mx hmx hq =>
            v2Obs_cell64_dom_eq (st + 168#64) lh sh (F := cell64 (st + 176#64) sn ⋆ FlcD) mx
              (by dsimp only [FlcD]; unfold v2IndTcOuterMem sfLocalCtxMem at hmx
                  rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                    show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                    show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
              fun mX hmX =>
              v2Obs_cell64_dom_eq (st + 176#64) ln sn (F := cell64 (st + 168#64) lh ⋆ FlcD) mX
                (by fperm hmX) fun mY hmY =>
                hq mY (by dsimp only [FlcD] at hmY; unfold v2IndTcOuterMem sfLocalCtxMem
                          rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                            show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                            show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmY)
        exact ⟨b1, b2, b3, b4, b5, b6, b7, hSav3,
          v2HeapInv_weaken (fun q => by simp only [Rkeep0, bagAdd]; omega) b9, hSp3b,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSp3b
            q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
             rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
               show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
               show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm3b⟩
      have hLhNe0 : lh ≠ 0#64 := by
        cases hPre3.2.2.2.2.2.2.2.1 with | nil => decide | cons _ hc _ _ => exact hc.1
      refine ⟨_, v2_pos_dec_extra_step hDec hLhNe0 hPre3b fun _ H4 m4 hLe34 hPre4 => ?_,
        fun _ _ h => h⟩
      have hLe04 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0E)) H0 H4 :=
        LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0E, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03 (fun _ hq => TwoZoneReach.root hq)
            p hp))
      exact hCont rc2 ta2 H4 m4 hta2 hRcImp hLe04 hPre4
    by_cases hcn : cur ≠ 0#64
    · rw [ite_eq_left hcn]
      exact ⟨_, v2_pos_dec_extra_step hDec hcn hPre2 fun _ H3 m3 hLe23 hPre3 =>
        hRestLctx H3 m3 (LkHeapLeOn.trans hLe0 (hLe23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
            p hp))) hPre3, fun _ _ h => h⟩
    · rw [ite_eq_right hcn]
      have hc0 : cur = 0#64 := Classical.not_not.mp hcn; subst hc0
      have hPre2' := v2_pos_tcPre_rebag (R2 := Rkeep0) (fun q => by
        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre2
      exact hRestLctx H m2 hLe0 hPre2'
  have hAfterNp : ∀ (rc1 : BitVec 32), (rc1 = 0#32 → rc0 = 0#32) →
      (if rc1 = 0#32 then v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32
          (st, cur, 0#64, ()) (fun vid m2 =>
            let rc2 := if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32
            if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ =>
              v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2))))) m2
            else v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2)))) m2) m
       else if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ =>
         v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
           (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc1))))) m
       else v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
         (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc1)))) m) := by
    intro rc1 hRc1Imp
    by_cases hr1 : rc1 = 0#32
    · rw [ite_eq_left hr1]
      have hCurNe : cur ≠ 0#64 := hCurRc0 (hRc1Imp hr1)
      obtain ⟨curE, hCurL⟩ := hCurOk hCurNe
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      have hLift : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
          HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) p := fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq => TwoZoneReach.root hq)
            p hp)
      let Rva : Bag := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep0)))
      let Fva : Mem 64 → Prop := td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        sfNameGenMem (st + 192#64) ngPfx ng ⋆
        v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun _ m2 => ∃ ta2, ta2.length = 32 ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
             (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
               (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m2)
        hValApp ⟨rt, pool, nparams, indName, indConst, nindices, par, ta, [], H, ext, Rva,
          curE, indConstE, indNm, Fva, hnpLe, hniLe, hparL, htaL, fun h => absurd rfl h,
          hPre.2.2.2.2.2.2.2.2.1,
          hCurL, TwoZoneReach.root (by simp only [Rva, rcSupp, bagAdd, v2BagOfOptPtr,
            ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega),
          liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hIndCR0 hIndC0, hLift _ hIndCR0,
          liveNameIn_mono_on hLe0_k (heapClosed_reach H0 _) hIndNmR0 hIndNm0, hLift _ hIndNmR0,
          (fun j hj hjl => let ⟨fid, hFv, hPR⟩ := hPar0 j hj hjl
            ⟨.fvar fid, liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hPR hFv, hLift _ hPR⟩),
          fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
            dsimp only [Fva] at hmx; simp only [↓reduceIte] at hmx
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx),
          by dsimp only [Fva]; simp only [↓reduceIte]
             unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
          fun _ ta2 _ m2 _ hta2 _ _ hm2 => ⟨ta2, hta2, by
            dsimp only [Fva] at hm2; simp only [↓reduceIte] at hm2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hm2⟩⟩)
        fun vid m2 ⟨ta2, hta2, hm2⟩ => ?_
      have hSp2 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
          (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) :=
        v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq => by
          have hArrDom : ∀ {a : BitVec 64} {xs ys : List (BitVec 64)}, xs.length = ys.length →
              ∀ {G : Mem 64 → Prop} {mz : Mem 64}, (array64 a xs ⋆ G) mz →
                (∀ m0, (array64 a ys ⋆ G) m0 → q ∈ m0) → q ∈ mz := by
            intro a xs; induction xs generalizing a with
            | nil => intro ys hl _ _ hm hk; cases ys <;> simp at hl; exact hk _ hm
            | cons x xs ihA =>
              intro ys hl G mz hm hk; cases ys with
              | nil => simp at hl
              | cons y ys =>
                simp only [array64] at hm
                exact v2Obs_cell64_dom_eq a y x (F := array64 (a + 8#64) xs ⋆ G) mz (by fperm hm)
                  fun mA hmA => ihA (Nat.succ.inj hl) (G := cell64 a y ⋆ G) (by fperm hmA)
                    fun mB hmB => hk mB (by simp only [array64]; fperm hmB)
          exact hArrDom (hta2.trans htaL.symm)
            (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)
            fun mA hmA => hq mA (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hmA)
      have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
          (bagAdd (v2BagOfOptPtr cur) Rkeep0)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 :=
        ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
         hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp2,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp2 q c hq
           mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm2⟩
      exact hFinish _ ta2 m2 hta2 (fun _ => hRc1Imp hr1) hPre2
    · rw [ite_eq_right hr1]; exact hFinish rc1 ta m htaL hRc1Imp hPre
  unfold v2IndCtorAfterTele; dsimp only
  by_cases hrc0 : rc0 = 0#32
  · rw [ite_eq_left hrc0]
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
      ?_⟩
    dsimp only
    by_cases hlt : i.ult nparams = true
    · rw [ite_eq_left hlt]; exact hAfterNp 13#32 (fun h => absurd h (by decide))
    · rw [ite_eq_right hlt]; exact hAfterNp 0#32 (fun _ => hrc0)
  · rw [ite_eq_right hrc0]; exact hAfterNp rc0 id

end

#assert_std3 zs3_dupLoop_walk
#assert_std3 zs3_fieldUniv_walk
#assert_std3 zs3_tele_ver_walk
#assert_std3 zs3_afterTele_ver

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS3Base
