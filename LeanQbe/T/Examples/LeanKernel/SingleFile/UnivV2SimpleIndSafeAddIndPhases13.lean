/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndPhases
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndPhases13

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeCheckRecBase
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeAddIndPhases
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeAddIndPhases13 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Continuation Extractor & Slice Helpers -/

/-- Continuation starting at `if (rc == 0) rc = lk_v2_ind_check_flags_and_elim(st);`
(Phases 2–6). -/
@[expose] def v2AiPhases23Expr (tcCtx rt pool envRaw decl outErr st : BitVec 64) (rc1 : BitVec 32) :
    Expr Val Cont [i32] :=
  v2KCall (bs := [i32]) (rc1, ()) (v2AiPhases13Expr tcCtx rt pool envRaw decl outErr st)

private theorem v2_ai_dom_cell64 {a v1 v2 q : BitVec 64} {P : Mem 64 → Prop}
    (h : ∀ mx, (cell64 a v1 ⋆ P) mx → q ∈ mx) : ∀ mx, (cell64 a v2 ⋆ P) mx → q ∈ mx := by
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell64 a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact fun mx hmx => v2_extFramed_cell64_upd (v2 := v2) hE q 1 (by
    simp only [AllocMap.insert, ↓reduceIte]) mx hmx

private theorem v2_ai_dom_cell32 {a q : BitVec 64} {v1 v2 : BitVec 32} {P : Mem 64 → Prop}
    (h : ∀ mx, (cell (t := i32) a v1 ⋆ P) mx → q ∈ mx) :
    ∀ mx, (cell (t := i32) a v2 ⋆ P) mx → q ∈ mx := by
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell (t := i32) a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact fun mx hmx => v2_extFramed_cell32_upd (v2 := v2) hE q 1 (by
    simp only [AllocMap.insert, ↓reduceIte]) mx hmx

/-! ## 2. Phases 2–3 (`check_flags_and_elim` + `check_ctors` → `v2_ai_phases46_wp`) -/

private theorem v2_ai_phase2_step {Γ : Env} {Q : Post [i32]}
    {rt pool envRaw st stRaw hooks lparams nparams indType indName origTy ctors nctors levels1
      indConst1 resLvl1 recNm1 lh1 ln1 ngPfx ng1 nPInit1 nIdx1 tmpFv0 : BitVec 64}
    {isNz1 te1 : BitVec 32}
    {params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
      lctxN1 : List (BitVec 64)}
    {stCap : Nat} {H0 H2 : LkHeapMap} {ext0 ext2 : AllocMap}
    {ed0 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indT : LkInductiveType} {indNm : LkName} {uRes : LkLevel}
    {mF_actual m2 : Mem 64}
    (hCheckFlags : Γ.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hlpsNodup : lps.Nodup) (hncEq : nctors.toNat = indT.ctors.length)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty indT indType)
    (hIndTR0 : HeapReach H0 (rcSupp R0) indType)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      indT.ctors ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hResNe : resLvl1 ≠ 0#64) (hRes2 : LiveLevelIn H2 resLvl1 uRes)
    (hSt2 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels1 indConst1 resLvl1 0#64 recNm1 isNz1 0#32 0#32 0#32 0#32 0#32 0#32 te1
      lh1 ln1 ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
      params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H2 ext2 ed0 td2 m2)
    (hPost : ∀ (rc2 : BitVec 32) (elimLvl1 : BitVec 64)
      (isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 : BitVec 32) (H3 : LkHeapMap) (m3 : Mem 64),
      let Rbase0 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
        (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr resLvl1)
          (bagAdd (v2BagOfOptPtr indConst1) (bagAdd (v2BagOfOptPtr levels1) R0)))))
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh1) Rbase0))) H2 H3 →
      (rc2 = 0#32 → elimLvl1 ≠ 0#64 ∧
        ((elimLvl1 = 1#64 ∧ LiveLevelIn H3 elimLvl1 .zero) ∨
          ∃ uNm, LiveLevelIn H3 elimLvl1 (.param uNm))) →
      v2AiStateInv rt pool envRaw st stRaw hooks
        lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
        levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
          te1
        lh1 ln1 ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
        params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
        H3 ext2 ed0 td2 m3 →
      Q (rc2, ()) m3) :
    Γ "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m2 Q (fun _ _ _ _ => False) := by
  let Rpre0 := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr resLvl1)
      (bagAdd (v2BagOfOptPtr indConst1) (bagAdd (v2BagOfOptPtr levels1) R0))))
  let Rbase0 := bagAdd (v2BagOfOptPtr ngPfx) Rpre0
  rcases hSt2 with ⟨hextSt2, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
    _, _, hnP, _, _, hle02, hKeep02, hEnv2, hTc2, hAr2, hNg2, hLc2, hInv2, hSp2, hm2⟩
  let R_cf := bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2IndStBag minors0 indices0 params1
    0#64 0#64 nPInit1 0#64 0#64 recNm1 0#64 resLvl1 indConst1 levels1 lh1 ngPfx) R0))
  let F_cf_outer := cell64 (st + 16#64) envRaw ⋆ cell64 (st + 24#64) stRaw ⋆
    cell64 (st + 32#64) hooks ⋆ cell64 (st + 72#64) origTy ⋆
    cell64 (st + 96#64) levels1 ⋆ cell64 (st + 104#64) indConst1 ⋆
    cell64 (st + 128#64) recNm1 ⋆ cell (t := i32) (st + 164#64) te1 ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
    cell64 (st + 208#64) nPInit1 ⋆ cell64 (st + 224#64) 0#64 ⋆
    cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
    cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) tmpFv0 ⋆ array64 (st + 272#64) params1 ⋆
    array64 (st + 400#64) indices0 ⋆ array64 (st + 528#64) minors0 ⋆
    array64 (st + 1040#64) added0 ⋆ array64 (st + 1584#64) seen0 ⋆
    array64 (st + 2096#64) ta0 ⋆ array64 (st + 2352#64) ti0 ⋆
    array64 (st + 2480#64) ui0 ⋆ array64 (st + 2608#64) bu0 ⋆
    array64 (st + 3120#64) uv0 ⋆ array64 (st + 3632#64) vv0 ⋆
    array64 (st + 4144#64) xs0 ⋆ array64 (st + 4400#64) rulesArr0 ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
  let F_cf := F_cf_outer ⋆ td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H2, ext2) envRaw
  have hCfPerm : ∀ (el : BitVec 64) (i1 i2 i3 i4 i5 i6 : BitVec 32) (mx : Mem 64),
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels1 indConst1 resLvl1 el recNm1 isNz1 i1 i2 i3 i4 i5 i6 te1 ⋆
       v2IndStCtxMem st lh1 ln1 pool ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
       v2IndStArrsMem st params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0
         rulesArr0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) mx ↔
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl1 el
        isNz1 i1 i2 i3 i4 i5 i6 nIdx1 F_cf_outer mx := by
    intro el i1 i2 i3 i4 i5 i6 mx
    unfold v2IndStHdrMem v2IndStCtxMem v2IndStArrsMem v2CfSliceMem
    dsimp only [F_cf_outer]; constructor <;> (intro h; fperm h)
  have hFrCf : LkExtFramed ext2 (v2CfSliceMem st rt pool lparams nparams indType indName ctors
      nctors resLvl1 0#64 isNz1 0#32 0#32 0#32 0#32 0#32 0#32 nIdx1 F_cf) := by
    intro q c hq mx hmx
    refine v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool) hSp2 q c hq mx ?_
    obtain ⟨m1, m2', hu, hd, hm1, hm2'⟩ := sep_iff.mp (by
      unfold v2CfSliceMem at hmx ⊢; dsimp only [F_cf] at hmx; fperm hmx :
      (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl1 0#64
         isNz1 0#32 0#32 0#32 0#32 0#32 0#32 nIdx1 F_cf_outer ⋆
       (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H2, ext2) envRaw)) mx)
    have h1 := sep_iff.mpr ⟨m1, m2', hu, hd, (hCfPerm 0#64 0#32 0#32 0#32 0#32 0#32 0#32 m1).2
      hm1, hm2'⟩
    fperm h1
  have hmCf : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl1 0#64
        isNz1 0#32 0#32 0#32 0#32 0#32 0#32 nIdx1 F_cf) m2 := by
    obtain ⟨m1, m2', hu, hd, hm1, hm2'⟩ := sep_iff.mp (by fperm hm2 :
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors levels1 indConst1 resLvl1 0#64 recNm1 isNz1 0#32 0#32 0#32 0#32 0#32 0#32 te1 ⋆
        v2IndStCtxMem st lh1 ln1 pool ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
        v2IndStArrsMem st params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0
          rulesArr0 stRaw ⋆
        region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) ⋆
       (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ td2.mem (H2, ext2) stRaw rt pool envRaw ⋆
        ed0.mem (H2, ext2) envRaw)) m2)
    have h1 := sep_iff.mpr ⟨m1, m2', hu, hd, (hCfPerm 0#64 0#32 0#32 0#32 0#32 0#32 0#32 m1).1
      hm1, hm2'⟩
    unfold v2CfSliceMem at h1 ⊢; dsimp only [F_cf]; fperm h1
  have hR0ToCf : ∀ q, rcSupp R0 q → rcSupp R_cf q := fun q hq => by
    simp only [rcSupp, R_cf, bagAdd] at hq ⊢; omega
  apply hCheckFlags
  refine ⟨rt, pool, lparams, nparams, indType, indName, ctors, nctors, resLvl1,
    isNz1, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, nIdx1, H2, ext2, R_cf, lps, indT, indNm,
    uRes, F_cf, hlpsNodup, hncEq,
    liveLpsIn_mono_on hle02 v2Step hLpsR0 hLps0,
    heapReach_mono_roots hR0ToCf (v2RMono hle02 hLpsR0),
    (by
      rcases indT with ⟨nm_, ty_, cs_, imp_, ik_, hp_, he_, hle_⟩
      rcases hIndT0 with ⟨np, tp, cp, hc, hnm, hty, hcs⟩
      have ⟨e0, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
      have ⟨e1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
      have ⟨e2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 2) (by simp) (by simp)
      exact ⟨np, tp, cp, lkTwoZoneCtor_monoOn hle02.to_lkHeapMonoOn hIndTR0 hc,
        liveNameIn_mono_on hle02 v2Step (TwoZoneReach.step hIndTR0 e0) hnm,
        liveExprIn_mono_on hle02 v2Step (TwoZoneReach.step hIndTR0 e1) hty,
        lkListRealizes_monoOn hle02.to_lkHeapMonoOn v2Step
          (fun _ _ hR h => by
            rcases h with ⟨nmP, tyP, hcC, hnmC, htyC⟩
            have ⟨c0, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcC (k := 0) (by simp) (by simp)
            have ⟨c1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcC (k := 1) (by simp) (by simp)
            exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle02.to_lkHeapMonoOn hR hcC,
              liveNameIn_mono_on hle02 v2Step (TwoZoneReach.step hR c0) hnmC,
              liveExprIn_mono_on hle02 v2Step (TwoZoneReach.step hR c1) htyC⟩)
          (TwoZoneReach.step hIndTR0 e2) hcs⟩),
    liveNameIn_mono_on hle02 v2Step hIndNmR0 hIndNm0,
    heapReach_mono_roots hR0ToCf (v2RMono hle02 hIndNmR0),
    lkListRealizes_monoOn hle02.to_lkHeapMonoOn v2Step
      (fun _ _ hR h => by
        rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
        have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
        have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
        exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle02.to_lkHeapMonoOn hR hc,
          liveNameIn_mono_on hle02 v2Step (TwoZoneReach.step hR h1) hnm,
          liveExprIn_mono_on hle02 v2Step (TwoZoneReach.step hR h2) hty⟩)
      hCtorsR0 hCtors0,
    heapReach_mono_roots hR0ToCf (v2RMono hle02 hCtorsR0),
    hRes2, TwoZoneReach.root (by
      simp only [rcSupp, R_cf, v2IndStBag, bagAdd, v2BagOfOptPtr,
        hResNe, ↓reduceIte, bagSingle]; omega),
    hInv2, hFrCf, hmCf,
    fun rc2 elimLvl1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 H3 m3 hle23 hInv3 hElimOk hm3 => ?_⟩
  have hle23_b : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh1) Rbase0))) H2 H3 :=
    hle23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, R_cf, Rbase0, Rpre0, v2IndStBag, bagAdd] at hq ⊢; omega) hp
  have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H3 :=
    lkHeapLeOn_reach_trans hle02 (hle23.anti fun p hp => heapReach_mono_roots hR0ToCf hp)
  have hInv3' : v2HeapInv H3 (bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2IndStBag minors0
      indices0 params1 0#64 0#64 nPInit1 0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1
      levels1 lh1 ngPfx) R0))) := by
    have hEq : bagAdd (v2BagOfOptPtr elimLvl1) R_cf =
        bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2IndStBag minors0 indices0 params1
          0#64 0#64 nPInit1 0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1 levels1 lh1 ngPfx)
          R0)) := by
      funext q; simp [R_cf, v2IndStBag, bagAdd, v2BagOfOptPtr, bagEmpty]; omega
    exact hEq ▸ hInv3
  have hEnv3 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv2
    (lkDecodePreservesOn_of_heapLeOn
      (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, R_cf, bagAdd] at hq ⊢; omega) hp)
      fun _ _ _ h => h) hInv3'.1.1
  have hTc3 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc2
    (lkDecodePreservesOn_of_heapLeOn
      (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, R_cf, bagAdd] at hq ⊢; omega) hp)
      fun _ _ _ h => h)
  have hAr3 := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv2 hAr2 hInv3'.1.1
    (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, R_cf, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hLc3 := v2_ct_lctx_mono_bag (R := v2BagOfOptPtr lh1)
    (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, R_cf, v2IndStBag, bagAdd] at hq ⊢; omega) hp)
    (fun _ => Nat.le_refl _) hLc2
  have hSp3 : v2ExtFramedSplit ext2 0#64 stRaw envRaw ed0 td2
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1
          hasLE1 isRec1 te1 ⋆
        v2IndStCtxMem st lh1 ln1 pool ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
        v2IndStArrsMem st params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0
          rulesArr0 stRaw ⋆
        region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) := by
    intro q c hq; rcases hSp2 q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right; intro mx hmx
      let RestCf := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl1 ⋆
        cell (t := i32) (st + 136#64) isNz1 ⋆ cell64 (st + 216#64) nIdx1 ⋆ F_cf_outer
      have h0 : ∀ m1, (cell64 (st + 120#64) 0#64 ⋆
          (cell (t := i32) (st + 140#64) 0#32 ⋆ (cell (t := i32) (st + 144#64) 0#32 ⋆
           (cell (t := i32) (st + 148#64) 0#32 ⋆ (cell (t := i32) (st + 152#64) 0#32 ⋆
            (cell (t := i32) (st + 156#64) 0#32 ⋆ (cell (t := i32) (st + 160#64) 0#32 ⋆
              RestCf))))))) m1 → q ∈ m1 :=
        fun m1 hm1 => hF m1 ((hCfPerm 0#64 0#32 0#32 0#32 0#32 0#32 0#32 m1).2 (by
          unfold v2CfSliceMem; dsimp only [RestCf] at hm1; fperm hm1))
      have h1 := v2_ai_dom_cell64 (a := st + 120#64) (v1 := 0#64) (v2 := elimLvl1) h0
      have h2 := v2_ai_dom_cell32 (a := st + 140#64) (v1 := 0#32) (v2 := isImp1)
        (P := cell64 (st + 120#64) elimLvl1 ⋆ cell (t := i32) (st + 144#64) 0#32 ⋆
          cell (t := i32) (st + 148#64) 0#32 ⋆ cell (t := i32) (st + 152#64) 0#32 ⋆
          cell (t := i32) (st + 156#64) 0#32 ⋆ cell (t := i32) (st + 160#64) 0#32 ⋆ RestCf)
        (fun m1 hm1 => h1 m1 (by fperm hm1))
      have h3 := v2_ai_dom_cell32 (a := st + 144#64) (v1 := 0#32) (v2 := isK1)
        (P := cell64 (st + 120#64) elimLvl1 ⋆ cell (t := i32) (st + 140#64) isImp1 ⋆
          cell (t := i32) (st + 148#64) 0#32 ⋆ cell (t := i32) (st + 152#64) 0#32 ⋆
          cell (t := i32) (st + 156#64) 0#32 ⋆ cell (t := i32) (st + 160#64) 0#32 ⋆ RestCf)
        (fun m1 hm1 => h2 m1 (by fperm hm1))
      have h4 := v2_ai_dom_cell32 (a := st + 148#64) (v1 := 0#32) (v2 := hasPrj1)
        (P := cell64 (st + 120#64) elimLvl1 ⋆ cell (t := i32) (st + 140#64) isImp1 ⋆
          cell (t := i32) (st + 144#64) isK1 ⋆ cell (t := i32) (st + 152#64) 0#32 ⋆
          cell (t := i32) (st + 156#64) 0#32 ⋆ cell (t := i32) (st + 160#64) 0#32 ⋆ RestCf)
        (fun m1 hm1 => h3 m1 (by fperm hm1))
      have h5 := v2_ai_dom_cell32 (a := st + 152#64) (v1 := 0#32) (v2 := hasEta1)
        (P := cell64 (st + 120#64) elimLvl1 ⋆ cell (t := i32) (st + 140#64) isImp1 ⋆
          cell (t := i32) (st + 144#64) isK1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
          cell (t := i32) (st + 156#64) 0#32 ⋆ cell (t := i32) (st + 160#64) 0#32 ⋆ RestCf)
        (fun m1 hm1 => h4 m1 (by fperm hm1))
      have h6 := v2_ai_dom_cell32 (a := st + 156#64) (v1 := 0#32) (v2 := hasLE1)
        (P := cell64 (st + 120#64) elimLvl1 ⋆ cell (t := i32) (st + 140#64) isImp1 ⋆
          cell (t := i32) (st + 144#64) isK1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
          cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 160#64) 0#32 ⋆ RestCf)
        (fun m1 hm1 => h5 m1 (by fperm hm1))
      have h7 := v2_ai_dom_cell32 (a := st + 160#64) (v1 := 0#32) (v2 := isRec1)
        (P := cell64 (st + 120#64) elimLvl1 ⋆ cell (t := i32) (st + 140#64) isImp1 ⋆
          cell (t := i32) (st + 144#64) isK1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
          cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 156#64) hasLE1 ⋆ RestCf)
        (fun m1 hm1 => h6 m1 (by fperm hm1))
      exact h7 mx (by
        have hx := (hCfPerm elimLvl1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 mx).1 (by fperm hmx)
        unfold v2CfSliceMem at hx; dsimp only [RestCf]; fperm hx)
  have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
      td2.mem (H3, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext2) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1
         hasLE1 isRec1 te1 ⋆
       v2IndStCtxMem st lh1 ln1 pool ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
       v2IndStArrsMem st params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0
         rulesArr0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) m3 := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H2) (HB := H3))
      (by unfold v2CfSliceMem at hm3; dsimp only [F_cf] at hm3; fperm hm3 :
        (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ _) m3)
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H2) (HB := H3)) (by fperm h1)
    obtain ⟨m1, m2', hu, hd, hm1, hm2'⟩ := sep_iff.mp (by
      unfold v2CfSliceMem; fperm h2 :
      (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl1 elimLvl1
         isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 nIdx1 F_cf_outer ⋆
       (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
        td2.mem (H3, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext2) envRaw)) m3)
    have h3 := sep_iff.mpr ⟨m1, m2', hu, hd,
      (hCfPerm elimLvl1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 m1).2 hm1, hm2'⟩
    fperm h3
  have hSt3 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te1
      lh1 ln1 ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
      params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H3 ext2 ed0 td2 m3 :=
    ⟨hextSt2, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
     by simp, by simp, hnP, by simp, fun k hk _ => by simp at hk, hle03, hKeep02,
     hEnv3, hTc3, hAr3, hNg2, hLc3, hInv3', hSp3, hm3'⟩
  exact hPost rc2 elimLvl1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 H3 m3 hle23_b hElimOk hSt3

private theorem v2_ai_phase3_step {Γ : Env} {Q : Post [i32]}
    {rt pool envRaw st stRaw hooks lparams nparams indType indName origTy ctors nctors levels1
      indConst1 resLvl1 elimLvl1 recNm1 lh1 ln1 ngPfx ng1 nPInit1 nIdx1 tmpFv0 : BitVec 64}
    {isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te1 : BitVec 32}
    {params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
      lctxN1 : List (BitVec 64)}
    {stCap : Nat} {H0 H2 H3 : LkHeapMap} {ext0 ext2 : AllocMap}
    {ed0 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indT : LkInductiveType} {indNm recNmV pfxNm : LkName}
    {origTyE indConstE : LkExpr} {uRes : LkLevel} {mF_actual m3 : Mem 64}
    (hCheckCtors : Γ.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool))
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nIdx1.toNat ≤ 16)
    (hncLe : indT.ctors.length ≤ 64) (hng1Le : ng1.toNat ≤ 32)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hOrig0 : LiveExprIn H0 origTy origTyE) (hOrigR0 : HeapReach H0 (rcSupp R0) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      indT.ctors ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hPfx2 : LiveNameIn H2 ngPfx pfxNm) (hPfxNe : ngPfx ≠ 0#64)
    (hRecNe : recNm1 ≠ 0#64) (hRecNm2 : LiveNameIn H2 recNm1 recNmV)
    (hnpEq : nPInit1 = nparams)
    (hPar2 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params1.length),
      ∃ fid, LiveExprIn H2 (params1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H2 lctxN1 fid)
    (hResNe : resLvl1 ≠ 0#64) (hRes2 : LiveLevelIn H2 resLvl1 uRes)
    (hIcNe : indConst1 ≠ 0#64) (hIc2 : LiveExprIn H2 indConst1 indConstE)
    (hLc2 : LiveLctxChainMemSafe H2 lctxN1 lh1)
    (hle23 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
        (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr resLvl1)
          (bagAdd (v2BagOfOptPtr indConst1) (bagAdd (v2BagOfOptPtr levels1) R0))))))))) H2 H3)
    (hSt3 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te1
      lh1 ln1 ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
      params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H3 ext2 ed0 td2 m3)
    (hPost : ∀ (rc3 : BitVec 32) (ng3 : BitVec 64) (te3 : BitVec 32)
      (ta3 seen3 : List (BitVec 64)) (H4 : LkHeapMap) (ext4 : AllocMap)
      (ed4 : LkDecodeEnvData) (td4 : LkDecodeTcStateData) (m4 : Mem 64),
      let Rbase0 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
        (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr resLvl1)
          (bagAdd (v2BagOfOptPtr indConst1) (bagAdd (v2BagOfOptPtr levels1) R0)))))
      ng3.toNat ≤ 2000032 →
      LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr elimLvl1) Rbase0)))) H3 H4 →
      (rc3 = 0#32 →
        (∀ k (_hk : k < indT.ctors.length) (hkl : k < seen3.length),
          ∃ nm, LiveNameIn H4 (seen3[k]'hkl) nm ∧
            HeapReach H4 (rcSupp (bagAdd (v2IndStBag minors0 indices0 params1 0#64 0#64 nPInit1
              0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1 levels1 lh1 ngPfx) R0)) (seen3[k]'hkl)) ∧
        (∀ c ∈ indT.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
          v2ForallArity c.type ≤ nparams.toNat + 64)) →
      v2AiStateInv rt pool envRaw st stRaw hooks
        lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
        levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
          te3
        lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
        params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
        H4 ext4 ed4 td4 m4 →
      Q (rc3, ()) m4) :
    Γ "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m3 Q (fun _ _ _ _ => False) := by
  let Rpre0 := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr resLvl1)
      (bagAdd (v2BagOfOptPtr indConst1) (bagAdd (v2BagOfOptPtr levels1) R0))))
  let Rbase0 := bagAdd (v2BagOfOptPtr ngPfx) Rpre0
  rcases hSt3 with ⟨hextSt3, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
    _, _, hnP, _, _, hle03, hKeep03, hEnv3, hTc3, hAr3, hNg3, hLc3, hInv3, hSp3, hm3⟩
  let RrestCc := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr elimLvl1)
      (bagAdd (v2BagOfOptPtr resLvl1) (bagAdd (v2BagOfOptPtr indConst1)
        (bagAdd (v2BagOfOptPtr levels1) R0)))))
  let RkeepCc := bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ngPfx) RrestCc)
  let F_cc := cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
    cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) levels1 ⋆ cell64 (st + 120#64) elimLvl1 ⋆
    cell (t := i32) (st + 136#64) isNz1 ⋆ cell (t := i32) (st + 144#64) isK1 ⋆
    cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
    cell64 (st + 208#64) nPInit1 ⋆ cell64 (st + 224#64) 0#64 ⋆
    cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
    cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) tmpFv0 ⋆ array64 (st + 400#64) indices0 ⋆
    array64 (st + 528#64) minors0 ⋆ array64 (st + 1040#64) added0 ⋆
    array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
    array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
    array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
    array64 (st + 4400#64) rulesArr0 ⋆ region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
  have hCcPerm : ∀ (ngX : BitVec 64) (teX : BitVec 32) (taX seenX : List (BitVec 64))
      (mx : Mem 64),
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1
         hasLE1 isRec1 teX ⋆
       v2IndStCtxMem st lh1 ln1 pool ngPfx ngX nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
       v2IndStArrsMem st params1 indices0 minors0 added0 seenX taX ti0 ui0 bu0 uv0 vv0 xs0
         rulesArr0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) mx ↔
      v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 teX
        (v2IndPosExtraMem st pool nparams indName indConst1 ngPfx ngX nIdx1 params1 taX
          (v2CcExtraMem st lparams origTy ctors resLvl1 recNm1 isImp1 hasPrj1 hasLE1 seenX
            F_cc)) mx := by
    intro ngX teX taX seenX mx
    unfold v2IndStHdrMem v2IndStCtxMem v2IndStArrsMem v2IndTcOuterMem v2IndPosExtraMem
      v2CcExtraMem
    dsimp only [F_cc]; constructor <;> (intro h; fperm h)
  have hPreCc : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3 ext2 ed0 td2 lctxN1
      (bagAdd (v2BagOfOptPtr ngPfx) RrestCc)
      (v2IndPosExtraMem st pool nparams indName indConst1 ngPfx ng1 nIdx1 params1 ta0
        (v2CcExtraMem st lparams origTy ctors resLvl1 recNm1 isImp1 hasPrj1 hasLE1 seen0
          F_cc)) m3 := by
    have hInvCc : v2HeapInv H3 (bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr ngPfx) RrestCc)))) := by
      have hEq : bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2IndStBag minors0 indices0 params1
          0#64 0#64 nPInit1 0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1 levels1 lh1 ngPfx) R0)) =
          bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr ngPfx) RrestCc))) := by
        funext q; simp [RrestCc, v2IndStBag, bagAdd, v2BagOfArrPrefix, v2BagOfOptPtr,
          bagEmpty]; omega
      exact hEq ▸ hInv3
    have hSpCc : v2ExtFramedSplit ext2 0#64 stRaw envRaw ed0 td2
        (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
          (v2IndPosExtraMem st pool nparams indName indConst1 ngPfx ng1 nIdx1 params1 ta0
            (v2CcExtraMem st lparams origTy ctors resLvl1 recNm1 isImp1 hasPrj1 hasLE1
              seen0 F_cc))) := by
      intro q c hq; rcases hSp3 q c hq with h | h | h | h | h | hF
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · right; right; right; right; right; intro mx hmx
        exact hF mx ((hCcPerm ng1 te1 ta0 seen0 mx).2 hmx)
    have hFrCc : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 te1 H3 ext2
        ed0 td2
        (v2IndPosExtraMem st pool nparams indName indConst1 ngPfx ng1 nIdx1 params1 ta0
          (v2CcExtraMem st lparams origTy ctors resLvl1 recNm1 isImp1 hasPrj1 hasLE1 seen0
            F_cc))) :=
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSpCc q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hmCc : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 te1 H3 ext2 ed0 td2
          (v2IndPosExtraMem st pool nparams indName indConst1 ngPfx ng1 nIdx1 params1 ta0
            (v2CcExtraMem st lparams origTy ctors resLvl1 recNm1 isImp1 hasPrj1 hasLE1
              seen0 F_cc))) m3 := by
      obtain ⟨m1, m2', hu, hd, hm1, hm2'⟩ := sep_iff.mp (by fperm hm3 :
        ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
            nctors levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1
            hasLE1 isRec1 te1 ⋆
          v2IndStCtxMem st lh1 ln1 pool ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
          v2IndStArrsMem st params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0
            rulesArr0 stRaw ⋆
          region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) ⋆
         (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆ td2.mem (H3, ext2) stRaw rt pool envRaw ⋆
          ed0.mem (H3, ext2) envRaw)) m3)
      have h1 := sep_iff.mpr ⟨m1, m2', hu, hd, (hCcPerm ng1 te1 ta0 seen0 m1).1 hm1, hm2'⟩
      unfold v2IndTcSliceMem; fperm h1
    exact ⟨hrtNe, by bv_omega, by bv_omega, hEnv3, hTc3, hAr3, hNg3, hLc3, hInvCc, hSpCc,
      hFrCc, hmCc⟩
  have hR0ToCc : ∀ q, rcSupp R0 q → rcSupp RkeepCc q := fun q hq => by
    simp only [rcSupp, RkeepCc, RrestCc, bagAdd] at hq ⊢; omega
  apply hCheckCtors
  refine ⟨envRaw, stRaw, lh1, ln1, lparams, nparams, indName, origTy, ctors, indConst1,
    ngPfx, ng1, nIdx1, resLvl1, recNm1, isImp1, hasPrj1, hasLE1, te1, params1, ta0, seen0,
    H3, ext2, ed0, td2, lctxN1, RrestCc, lps, indNm, recNmV, pfxNm, origTyE, indConstE,
    uRes, indT.ctors, F_cc,
    by bv_omega, hnpLe, hniLe, hncLe, hpL, htaL, hsL, by omega,
    liveLpsIn_mono_on hle03 v2Step hLpsR0 hLps0,
    heapReach_mono_roots hR0ToCc (v2RMono hle03 hLpsR0),
    liveNameIn_mono_on hle03 v2Step hIndNmR0 hIndNm0,
    heapReach_mono_roots hR0ToCc (v2RMono hle03 hIndNmR0),
    liveExprIn_mono_on hle03 v2Step hOrigR0 hOrig0,
    heapReach_mono_roots hR0ToCc (v2RMono hle03 hOrigR0),
    lkListRealizes_monoOn hle03.to_lkHeapMonoOn v2Step
      (fun _ _ hR h => by
        rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
        have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
        have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
        exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle03.to_lkHeapMonoOn hR hc,
          liveNameIn_mono_on hle03 v2Step (TwoZoneReach.step hR h1) hnm,
          liveExprIn_mono_on hle03 v2Step (TwoZoneReach.step hR h2) hty⟩)
      hCtorsR0 hCtors0,
    heapReach_mono_roots hR0ToCc (v2RMono hle03 hCtorsR0),
    liveExprIn_mono_on hle23 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hIcNe, ↓reduceIte, bagSingle]; omega)) hIc2,
    TwoZoneReach.root (by
      simp only [rcSupp, RrestCc, bagAdd, v2BagOfOptPtr, hIcNe, ↓reduceIte, bagSingle]; omega),
    liveLevelIn_mono_on hle23 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hResNe, ↓reduceIte, bagSingle]; omega)) hRes2,
    TwoZoneReach.root (by
      simp only [rcSupp, RrestCc, bagAdd, v2BagOfOptPtr, hResNe, ↓reduceIte, bagSingle]; omega),
    liveNameIn_mono_on hle23 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecNe, ↓reduceIte, bagSingle]; omega)) hRecNm2,
    TwoZoneReach.root (by
      simp only [rcSupp, RrestCc, bagAdd, v2BagOfOptPtr, hRecNe, ↓reduceIte, bagSingle]; omega),
    liveNameIn_mono_on hle23 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hPfxNe, ↓reduceIte, bagSingle]; omega)) hPfx2,
    (fun k hk hkl => by
      obtain ⟨fid, hL2, hFv2⟩ := hPar2 k hk hkl
      have hne : params1[k]'hkl ≠ 0#64 := by rcases hL2 with ⟨_, hc, _⟩; exact hc.1
      have hInB := v2_rec_arr_in_bag (n := nPInit1.toNat) (by rw [hnpEq]; exact hk) hkl hne
      have hLhR : lh1 ≠ 1#64 → HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh1) Rbase0)) lh1 :=
        fun h1 => by
        have h0 : lh1 ≠ 0#64 := fun h0 => by
          cases hLc2 with
          | nil => exact h1 rfl
          | @cons _ _ _ _ _ _ hc _ _ => exact hc.1 h0
        exact TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, h0, ↓reduceIte, bagSingle]; omega)
      exact ⟨fid, liveExprIn_mono_on hle23 v2Step
          (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)) hL2,
        v2FvarInLctx_mono (hle23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase0, Rpre0, bagAdd] at hq ⊢; omega) hp)
          hLc2 hLhR hFv2,
        TwoZoneReach.root (by simp only [rcSupp, RrestCc, bagAdd]; omega)⟩),
    hPreCc,
    fun rc3 ng3 te3 ta3 seen3 H4 ext4 ed4 td4 m4 hta3 hseen3 hng3Le hle34 hKeep34 _ hCcOk hTc4 =>
      ?_⟩
  have hextSt4 : ext4 st = some stCap :=
    hKeep34 st stCap (Or.inr (Or.inr fun mX hmX => by
      obtain ⟨_, h1⟩ : ∃ R, (cell64 st rt ⋆ R) mX := by
        unfold v2IndTcOuterMem at hmX; exact ⟨_, by fperm hmX⟩
      exact sep_mem_of_left h1 fun _ => cell64_mem_base)) ⟨hstNe, by omega, hstFit⟩ hextSt3
  have hKeep04 : ∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
      ext0 q = some c → ext4 q = some c := fun q c hq hbd heq0 => by
    rcases hq with rfl | rfl | hq
    · exact hKeep34 q c (Or.inl rfl) hbd (hKeep03 q c (Or.inl rfl) hbd heq0)
    · exact hKeep34 q c (Or.inr (Or.inl rfl)) hbd (hKeep03 q c (Or.inr (Or.inl rfl)) hbd heq0)
    · exact hKeep34 q c (Or.inr (Or.inr fun mX hmX => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mF_actual ⋆ R) mX := by
          unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmX; dsimp only [F_cc] at hmX
          exact ⟨_, by fperm hmX⟩
        exact sep_mem_of_left h1 fun _ h => h ▸ hq)) hbd (hKeep03 q c (Or.inr (Or.inr hq)) hbd heq0)
  have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H4 :=
    lkHeapLeOn_reach_trans hle03 (hle34.anti fun p hp => heapReach_mono_roots hR0ToCc hp)
  rcases hTc4 with ⟨_, _, _, hEnv4, hTc4', hAr4, hNg4, hLc4, hInv4, hSp4, _, hm4⟩
  have hInv4' : v2HeapInv H4 (bagAdd td4.bag (bagAdd ed4.bag (bagAdd (v2IndStBag minors0
      indices0 params1 0#64 0#64 nPInit1 0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1
      levels1 lh1 ngPfx) R0))) := by
    have hEq : bagAdd td4.bag (bagAdd ed4.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr ngPfx) RrestCc))) =
        bagAdd td4.bag (bagAdd ed4.bag (bagAdd (v2IndStBag minors0 indices0 params1
          0#64 0#64 nPInit1 0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1 levels1 lh1 ngPfx)
          R0)) := by
      funext q; simp [RrestCc, v2IndStBag, bagAdd, v2BagOfArrPrefix, v2BagOfOptPtr,
        bagEmpty]; omega
    exact hEq ▸ hInv4
  have hSp4' : v2ExtFramedSplit ext4 0#64 stRaw envRaw ed4 td4
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1
          hasLE1 isRec1 te3 ⋆
        v2IndStCtxMem st lh1 ln1 pool ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
        v2IndStArrsMem st params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0
          rulesArr0 stRaw ⋆
        region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) := by
    intro q c hq; rcases hSp4 q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right; intro mx hmx
      exact hF mx ((hCcPerm ng3 te3 ta3 seen3 mx).1 (by fperm hmx))
  have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext4 ⋆
      td4.mem (H4, ext4) stRaw rt pool envRaw ⋆ ed4.mem (H4, ext4) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1
         hasLE1 isRec1 te3 ⋆
       v2IndStCtxMem st lh1 ln1 pool ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
       v2IndStArrsMem st params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0
         rulesArr0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) m4 := by
    unfold v2IndTcSliceMem at hm4
    obtain ⟨m1, m2', hu, hd, hm1, hm2'⟩ := sep_iff.mp (by fperm hm4 :
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te3 _ ⋆
       (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext4 ⋆ td4.mem (H4, ext4) stRaw rt pool envRaw ⋆
        ed4.mem (H4, ext4) envRaw)) m4)
    have h1 := sep_iff.mpr ⟨m1, m2', hu, hd, (hCcPerm ng3 te3 ta3 seen3 m1).2 hm1, hm2'⟩
    fperm h1
  have hSt4 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3
      lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
      params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H4 ext4 ed4 td4 m4 :=
    ⟨hextSt4, hpL, hiL, hmL, haL, hseen3, hta3, htiL, huiL, hbL, huL, hvL, hxL, hrL,
     by simp, by simp, hnP, by simp, fun k hk _ => by simp at hk, hle04, hKeep04,
     hEnv4, hTc4', hAr4, hNg4, hLc4, hInv4', hSp4', hm4'⟩
  exact hPost rc3 ng3 te3 ta3 seen3 H4 ext4 ed4 td4 m4 (by omega)
    (hle34.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, RrestCc, bagAdd] at hq ⊢; omega) hp)
    (fun h30 => by
      obtain ⟨hSeen, hAr⟩ := hCcOk h30
      exact ⟨fun k hk hkl => by
        obtain ⟨nm, hL, hR⟩ := hSeen k hk hkl
        exact ⟨nm, hL, heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, RrestCc, v2IndStBag, bagAdd] at hq ⊢; omega) hR⟩,
        hAr⟩)
    hSt4

theorem v2_ai_phases23_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw decl outErr st stRaw hooks mrdP fuelP lparams nparams indType indName
      origTy ctors nctors levels1 indConst1 resLvl1 recNm1 lh1 ln1 ngPfx ng1 nPInit1 nIdx1
      tmpFv0 : BitVec 64}
    {errP padP oe0 rc1 isNz1 te1 : BitVec 32}
    {params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
      lctxN1 : List (BitVec 64)}
    {stCap : Nat} {H0 H2 : LkHeapMap} {ext0 ext2 : AllocMap}
    {ed0 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indT : LkInductiveType} {indNm pfxNm : LkName} {origTyE : LkExpr}
    {F : Mem 64 → Prop} {mF_actual m2 : Mem 64}
    (hCheckFlags : Γ.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hCheckCtors : Γ.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool))
    (hDeclInd : Γ.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc)
    (hDeclRec : Γ.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool))
    (hCheckRec : Γ.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool))
    (hClean : Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hDestroy : Γ.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nIdx1.toNat ≤ 16)
    (hlpsNodup : lps.Nodup) (hncEq : nctors.toNat = indT.ctors.length)
    (hncLe : indT.ctors.length ≤ 64) (hng1Le : ng1.toNat ≤ 32)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty indT indType)
    (hIndTR0 : HeapReach H0 (rcSupp R0) indType)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hOrig0 : LiveExprIn H0 origTy origTyE) (hOrigR0 : HeapReach H0 (rcSupp R0) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      indT.ctors ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hPfx2 : LiveNameIn H2 ngPfx pfxNm)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hRc1Ok : rc1 = 0#32 →
      recNm1 ≠ 0#64 ∧ (∃ rN, LiveNameIn H2 recNm1 rN) ∧
      levels1 ≠ 0#64 ∧ LiveLevelsIn H2 levels1 (lps.map LkLevel.param) ∧
      nPInit1 = nparams ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < params1.length),
        ∃ fid, LiveExprIn H2 (params1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H2 lctxN1 fid) ∧
      resLvl1 ≠ 0#64 ∧ (∃ uR, LiveLevelIn H2 resLvl1 uR) ∧
      indConst1 ≠ 0#64 ∧ (∃ icE, LiveExprIn H2 indConst1 icE))
    (hSt2 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels1 indConst1 resLvl1 0#64 recNm1 isNz1 0#32 0#32 0#32 0#32 0#32 0#32 te1
      lh1 ln1 ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
      params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H2 ext2 ed0 td2 m2)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2AiPhases23Expr tcCtx rt pool envRaw decl outErr st rc1)
      m2 := by
  let Rpre0 := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr resLvl1)
      (bagAdd (v2BagOfOptPtr indConst1) (bagAdd (v2BagOfOptPtr levels1) R0))))
  let Rbase0 := bagAdd (v2BagOfOptPtr ngPfx) Rpre0
  have hPfxNe : ngPfx ≠ 0#64 := by
    cases pfxNm with
    | anonymous => rw [hPfx2]; decide
    | str _ _ => rcases hPfx2 with ⟨_, _, hc, _⟩; exact hc.1
    | num _ _ => rcases hPfx2 with ⟨_, _, hc, _⟩; exact hc.1
  conv => arg 4; whnf
  -- Phase 2 join (`if (rc == 0) rc = lk_v2_ind_check_flags_and_elim(st)`)
  refine wp_join_group (ts := [i32])
    (fun (rc2, ()) m3 =>
      ∃ (elimLvl1 : BitVec 64) (isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 : BitVec 32)
        (H3 : LkHeapMap),
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh1) Rbase0))) H2 H3 ∧
        (rc2 = 0#32 → rc1 = 0#32 ∧ elimLvl1 ≠ 0#64 ∧
          ((elimLvl1 = 1#64 ∧ LiveLevelIn H3 elimLvl1 .zero) ∨
            ∃ uNm, LiveLevelIn H3 elimLvl1 (.param uNm))) ∧
        v2AiStateInv rt pool envRaw st stRaw hooks
          lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
          levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
            te1
          lh1 ln1 ngPfx ng1 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
          params1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
          H3 ext2 ed0 td2 m3)
    (fun _J2 ⟨rc2, ()⟩ m3 ⟨elimLvl1, isImp1, isK1, hasPrj1, hasEta1, hasLE1, isRec1, H3,
        hle23, hRc2Ok, hSt3⟩ => by
      -- Phase 3 join (`if (rc == 0) rc = lk_v2_ind_check_ctors(st)`)
      refine wp_join_group (ts := [i32])
        (fun (rc3, ()) m4 =>
          ∃ (ng3 : BitVec 64) (te3 : BitVec 32) (ta3 seen3 : List (BitVec 64))
            (H4 : LkHeapMap) (ext4 : AllocMap) (ed4 : LkDecodeEnvData) (td4 : LkDecodeTcStateData),
            ng3.toNat ≤ 2000032 ∧
            LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr elimLvl1) Rbase0)))) H3 H4 ∧
            (rc3 = 0#32 → rc2 = 0#32 ∧
              (∀ k (_hk : k < indT.ctors.length) (hkl : k < seen3.length),
                ∃ nm, LiveNameIn H4 (seen3[k]'hkl) nm ∧
                  HeapReach H4 (rcSupp (bagAdd (v2IndStBag minors0 indices0 params1 0#64 0#64
                    nPInit1
                    0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1 levels1 lh1 ngPfx) R0))
                      (seen3[k]'hkl)) ∧
              (∀ c ∈ indT.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
                v2ForallArity c.type ≤ nparams.toNat + 64)) ∧
            v2AiStateInv rt pool envRaw st stRaw hooks
              lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
              levels1 indConst1 resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1
                isRec1 te3
              lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv0
              params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
              H4 ext4 ed4 td4 m4)
        (fun _J3 ⟨rc3, ()⟩ m4 ⟨ng3, te3, ta3, seen3, H4, ext4, ed4, td4, hng3Le, hle34, hRc3Ok,
          hSt4⟩ => by
          -- Hand off to `v2_ai_phases46_wp`!
          have hRc3Carry : ∃ (recNmV : LkName) (indConstE : LkExpr) (elimLvlV : LkLevel),
              rc3 = 0#32 →
                nPInit1 = nparams ∧
                (∀ k (_hk : k < nctors.toNat) (hkl : k < seen3.length),
                  ∃ nm, LiveNameIn H4 (seen3[k]'hkl) nm ∧
                    HeapReach H4 (rcSupp (bagAdd (v2IndStBag minors0 indices0 params1 0#64 0#64
                      nPInit1
                      0#64 0#64 recNm1 elimLvl1 resLvl1 indConst1 levels1 lh1 ngPfx) R0))
                        (seen3[k]'hkl)) ∧
                (∀ c ∈ indT.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
                  v2ForallArity c.type ≤ nparams.toNat + 64) ∧
                LiveExprIn H4 indConst1 indConstE ∧
                HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
                  nPInit1.toNat params1)
                  (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr elimLvl1)
                    (bagAdd (v2BagOfOptPtr resLvl1) (bagAdd (v2BagOfOptPtr indConst1)
                      (bagAdd (v2BagOfOptPtr levels1) R0)))))))) indConst1 ∧
                LiveNameIn H4 recNm1 recNmV ∧
                HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
                  nPInit1.toNat params1)
                  (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr elimLvl1)
                    (bagAdd (v2BagOfOptPtr resLvl1) (bagAdd (v2BagOfOptPtr indConst1)
                      (bagAdd (v2BagOfOptPtr levels1) R0)))))))) recNm1 ∧
                LiveLevelsIn H4 levels1 (lps.map LkLevel.param) ∧ (∀ u ∈ lps.map LkLevel.param,
                  u.DepthBounded) ∧
                HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
                  nPInit1.toNat params1)
                  (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr elimLvl1)
                    (bagAdd (v2BagOfOptPtr resLvl1) (bagAdd (v2BagOfOptPtr indConst1)
                      (bagAdd (v2BagOfOptPtr levels1) R0)))))))) levels1 ∧
                LiveLevelIn H4 elimLvl1 elimLvlV ∧ elimLvlV.DepthBounded ∧
                HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
                  nPInit1.toNat params1)
                  (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr elimLvl1)
                    (bagAdd (v2BagOfOptPtr resLvl1) (bagAdd (v2BagOfOptPtr indConst1)
                      (bagAdd (v2BagOfOptPtr levels1) R0)))))))) elimLvl1 ∧
                LiveNameIn H4 ngPfx pfxNm ∧
                (∀ k (_hk : k < nparams.toNat) (hkl : k < params1.length),
                  ∃ fid, LiveExprIn H4 (params1[k]'hkl) (.fvar fid) ∧
                    HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
                      nPInit1.toNat params1)
                      (bagAdd (v2BagOfOptPtr recNm1) (bagAdd (v2BagOfOptPtr elimLvl1)
                        (bagAdd (v2BagOfOptPtr resLvl1) (bagAdd (v2BagOfOptPtr indConst1)
                          (bagAdd (v2BagOfOptPtr levels1) R0)))))))) (params1[k]'hkl)) := by
            by_cases h30 : rc3 = 0#32
            · obtain ⟨h20, hSeen4, hArAll⟩ := hRc3Ok h30
              obtain ⟨h10, hElimNe, hElimDisj⟩ := hRc2Ok h20
              obtain ⟨hRecNe, ⟨recNmV, hRecNm2⟩, hLvlNe, hLvls2, hnpEq, hPar2, _, _, hIcNe,
                ⟨indConstE, hIc2⟩⟩ := hRc1Ok h10
              have hle24 : LkHeapLeOn (HeapReach H2 (rcSupp Rbase0)) H2 H4 :=
                lkHeapLeOn_reach_trans
                  (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                  (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              have hElim3 : ∃ elimLvlV, LiveLevelIn H3 elimLvl1 elimLvlV ∧
                elimLvlV.DepthBounded := by
                rcases hElimDisj with ⟨_, hZ⟩ | ⟨uNm, hP⟩
                · exact ⟨.zero, hZ, by
                  unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
                · exact ⟨.param uNm, hP, by
                  unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
              obtain ⟨elimLvlV, hElimL3, hElimDb⟩ := hElim3
              refine ⟨recNmV, indConstE, elimLvlV, fun _ => ?_⟩
              refine ⟨hnpEq, hncEq ▸ hSeen4, hArAll,
                liveExprIn_mono_on hle24 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, Rbase0, Rpre0, bagAdd, v2BagOfOptPtr,
                      hIcNe, ↓reduceIte, bagSingle]; omega)) hIc2,
                TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hIcNe, ↓reduceIte, bagSingle]; omega),
                liveNameIn_mono_on hle24 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, Rbase0, Rpre0, bagAdd, v2BagOfOptPtr,
                      hRecNe, ↓reduceIte, bagSingle]; omega)) hRecNm2,
                TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecNe, ↓reduceIte, bagSingle]; omega),
                liveLevelsIn_mono_on hle24 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, Rbase0, Rpre0, bagAdd, v2BagOfOptPtr,
                      hLvlNe, ↓reduceIte, bagSingle]; omega)) hLvls2,
                (fun u hu => by
                  rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
                  unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide),
                TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hLvlNe, ↓reduceIte, bagSingle]; omega),
                liveLevelIn_mono_on hle34 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr, hElimNe,
                      ↓reduceIte, bagSingle]; omega)) hElimL3,
                hElimDb,
                TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hElimNe, ↓reduceIte, bagSingle]; omega),
                liveNameIn_mono_on hle24 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, Rbase0, bagAdd, v2BagOfOptPtr, hPfxNe,
                      ↓reduceIte, bagSingle]; omega)) hPfx2,
                fun k hk hkl => by
                  obtain ⟨fid, hL2, _⟩ := hPar2 k hk hkl
                  have hne : params1[k]'hkl ≠ 0#64 := by rcases hL2 with ⟨_, hc, _⟩; exact hc.1
                  have hInB := v2_rec_arr_in_bag (n := nPInit1.toNat) (by
                    rw [hnpEq]; exact hk) hkl hne
                  exact ⟨fid, liveExprIn_mono_on hle24 v2Step
                    (TwoZoneReach.root (by simp only [rcSupp, Rbase0, Rpre0, bagAdd]; omega)) hL2,
                    TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)⟩⟩
            · exact ⟨.anonymous, .bvar 0, .zero, fun h => absurd h h30⟩
          obtain ⟨recNmV, indConstE, elimLvlV, hCarry⟩ := hRc3Carry
          have h46 := v2_ai_phases46_wp (decl := decl) (recNmV := recNmV) (indConstE := indConstE)
            (lvlUs := lps.map LkLevel.param) (elimLvlV := elimLvlV) (pfxNm := pfxNm)
            hDeclInd hDeclRec hCheckRec hClean hDestroy hrtNe hstNe hcap4952 hstFit
            hnpLe hniLe hncEq hncLe hng3Le hLps0 hLpsR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0
            hCtors0 hCtorsR0 hmFCall hCarry hSt4 hQ
          dsimp only [v2AiPhases46Expr, v2AiPhases23Expr, v2AiPhases13Expr] at h46
          exact h46)
        (fun J3 hJ3 => by
          by_cases h20 : rc2 = 0#32
          · subst h20
            obtain ⟨h10, _, _⟩ := hRc2Ok rfl
            obtain ⟨hRecNe, ⟨recNmV, hRecNm2⟩, _, _, hnpEq, hPar2, hResNe, ⟨uRes, hRes2⟩, hIcNe,
              ⟨indConstE, hIc2⟩⟩ := hRc1Ok h10
            have hLc2 : LiveLctxChainMemSafe H2 lctxN1 lh1 := by
              rcases hSt2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, hLc2, _, _, _⟩
              exact hLc2
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_ai_phase3_step hCheckCtors hrtNe hstNe hcap4952 hstFit hnpLe hniLe hncLe
                hng1Le hLps0 hLpsR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0 hPfx2 hPfxNe
                hRecNe hRecNm2 hnpEq hPar2 hResNe hRes2 hIcNe hIc2 hLc2 hle23 hSt3
                fun rc3 ng3 te3 ta3 seen3 H4 ext4 ed4 td4 m4 hng3Le hle34 hCcOk hSt4 => ?_
              dsimp only [wp]
              exact hJ3 (rc3, ()) m4 ⟨ng3, te3, ta3, seen3, H4, ext4, ed4, td4, hng3Le, hle34,
                (fun h30 => by obtain ⟨hS, hA⟩ := hCcOk h30; exact ⟨rfl, hS, hA⟩), hSt4⟩
          · sym => fsteps; ftactic =>
              exact ⟨ng1, te1, ta0, seen0, H3, ext2, ed0, td2, by omega,
                LkHeapLeOn.refl _ H3, fun h => absurd h h20, hSt3⟩))
    (fun J2 hJ2 => by
      by_cases h10 : rc1 = 0#32
      · subst h10
        obtain ⟨_, _, _, _, _, _, hResNe, ⟨uRes, hRes2⟩, _, _⟩ := hRc1Ok rfl
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_ai_phase2_step hCheckFlags hlpsNodup hncEq hLps0 hLpsR0 hIndT0 hIndTR0
            hIndNm0 hIndNmR0 hCtors0 hCtorsR0 hResNe hRes2 hSt2
            fun rc2 elimLvl1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 H3 m3 hle23_b hElimOk
              hSt3 => ?_
          dsimp only [wp]
          exact hJ2 (rc2, ()) m3 ⟨elimLvl1, isImp1, isK1, hasPrj1, hasEta1, hasLE1, isRec1, H3,
            hle23_b, fun h20 => ⟨rfl, hElimOk h20⟩, hSt3⟩
      · sym => fsteps; ftactic =>
          exact ⟨0#64, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, H2, LkHeapLeOn.refl _ H2,
            fun h => absurd h h10, hSt2⟩)

/-! ## 3. Phase 1 (`check_type` → `v2_ai_phases23_wp`) -/

theorem v2_ai_phases13_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw decl outErr st stRaw hooks mrdP fuelP lparams nparams indType indName
      origTy ctors nctors ngPfx tmpFv0 : BitVec 64}
    {errP padP oe0 : BitVec 32}
    {params0 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 : List (BitVec 64)}
    {stCap : Nat} {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap}
    {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indT : LkInductiveType} {indNm pfxNm : LkName} {origTyE : LkExpr}
    {F : Mem 64 → Prop} {mF_actual m1 : Mem 64}
    (hCheckType : Γ.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool))
    (hCheckFlags : Γ.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hCheckCtors : Γ.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool))
    (hDeclInd : Γ.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc)
    (hDeclRec : Γ.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool))
    (hCheckRec : Γ.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool))
    (hClean : Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hDestroy : Γ.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64)
    (hnpLe : nparams.toNat ≤ 16) (hlpsNodup : lps.Nodup)
    (hncEq : nctors.toNat = indT.ctors.length) (hncLe : indT.ctors.length ≤ 64)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty indT indType)
    (hIndTR0 : HeapReach H0 (rcSupp R0) indType)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hOrig0 : LiveExprIn H0 origTy origTyE) (hOrigR0 : HeapReach H0 (rcSupp R0) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      indT.ctors ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hPfx1 : LiveNameIn H1 ngPfx pfxNm)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hSt1 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32
      1#64 0#64 ngPfx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 tmpFv0
      params0 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 []
      H1 ext1 ed0 td0 m1)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2AiPhases13Expr tcCtx rt pool envRaw decl outErr st) m1 := by
  rcases hSt1 with ⟨hextSt1, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
    _, _, _, _, _, hle01, hKeep01, hEnv1, hTc1, hAr1, hNg1, hLc1, hInv1, hSp1, hm1⟩
  let F_ct := cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
    cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
    cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
    cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
    cell (t := i32) (st + 160#64) 0#32 ⋆ cell64 (st + 224#64) 0#64 ⋆
    cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
    cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) tmpFv0 ⋆
    array64 (st + 400#64) indices0 ⋆ array64 (st + 528#64) minors0 ⋆
    array64 (st + 1040#64) added0 ⋆ array64 (st + 1584#64) seen0 ⋆
    array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
    array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
    array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
    array64 (st + 4400#64) rulesArr0 ⋆ region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
  have hCtPerm : ∀ (lhX lnX icX ngX niX lvX rlX rnX npX : BitVec 64) (teX nzX : BitVec 32)
      (parX : List (BitVec 64)) (mx : Mem 64),
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors lvX icX rlX 0#64 rnX nzX 0#32 0#32 0#32 0#32 0#32 0#32 teX ⋆
       v2IndStCtxMem st lhX lnX pool ngPfx ngX npX niX 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
       v2IndStArrsMem st parX indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
         stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) mx ↔
      v2IndTcOuterMem st rt pool envRaw stRaw lhX lnX teX
        (v2IndPosExtraMem st pool nparams indName icX ngPfx ngX niX parX ta0
          (v2CtExtraMem st lparams origTy lvX rlX rnX nzX npX F_ct)) mx := by
    intro lhX lnX icX ngX niX lvX rlX rnX npX teX nzX parX mx
    unfold v2IndStHdrMem v2IndStCtxMem v2IndStArrsMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
    dsimp only [F_ct]; constructor <;> (intro h; fperm h)
  have hPreCt : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 0#32 H1 ext1 ed0 td0 []
      (bagAdd (v2BagOfOptPtr ngPfx) R0)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx 0#64 0#64 params0 ta0
        (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 0#32 0#64 F_ct)) m1 := by
    have hInvCt : v2HeapInv H1 (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr ngPfx) R0)))) := by
      have hEq : bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2IndStBag minors0 indices0 params0
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 1#64 ngPfx) R0)) =
          bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr ngPfx) R0))) := by
        funext q; simp [v2IndStBag, bagAdd, v2BagOfArrPrefix, v2BagOfOptPtr, bagEmpty]; omega
      exact hEq ▸ hInv1
    have hSpCt : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed0 td0
        (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx 0#64 0#64 params0 ta0
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 0#32 0#64 F_ct))) := by
      intro q c hq; rcases hSp1 q c hq with h | h | h | h | h | hF
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · right; right; right; right; right; intro mx hmx
        exact hF mx ((hCtPerm 1#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 params0 mx).2
          hmx)
    have hFrCt : LkExtFramed ext1 (v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 0#32 H1 ext1
      ed0 td0
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx 0#64 0#64 params0 ta0
          (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 0#32 0#64 F_ct))) :=
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSpCt q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hmCt : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 0#32 H1 ext1 ed0 td0
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx 0#64 0#64 params0 ta0
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 0#32 0#64 F_ct))) m1 := by
      obtain ⟨mA, mB, hu, hd, hmA, hmB⟩ := sep_iff.mp (by fperm hm1 :
        ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
            nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 ⋆
          v2IndStCtxMem st 1#64 0#64 pool ngPfx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
          v2IndStArrsMem st params0 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0
            rulesArr0 stRaw ⋆
          region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) ⋆
         (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ td0.mem (H1, ext1) stRaw rt pool envRaw ⋆
          ed0.mem (H1, ext1) envRaw)) m1)
      have h1 := sep_iff.mpr ⟨mA, mB, hu, hd,
        (hCtPerm 1#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 params0 mA).1 hmA, hmB⟩
      unfold v2IndTcSliceMem; fperm h1
    exact ⟨hrtNe, by bv_omega, by bv_omega, hEnv1, hTc1, hAr1, hNg1, hLc1, hInvCt, hSpCt, hFrCt,
      hmCt⟩
  have hR0ToCt : ∀ q, rcSupp R0 q → rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) R0)) q :=
    fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  conv => arg 4; whnf
  apply wp_call_of_spec; apply hCheckType; dsimp only [vals, Arg.val]
  refine ⟨envRaw, stRaw, lparams, nparams, indName, origTy, ngPfx, 0#64, 0#32, 0#32,
    params0, ta0, H1, ext1, ed0, td0, lps, indNm, pfxNm, origTyE, R0, F_ct,
    by bv_omega, hnpLe, hpL, htaL, by decide,
    liveLpsIn_mono_on hle01 v2Step hLpsR0 hLps0,
    heapReach_mono_roots hR0ToCt
      (v2RMono hle01 hLpsR0),
    liveNameIn_mono_on hle01 v2Step hIndNmR0 hIndNm0,
    v2RMono hle01 hIndNmR0,
    liveExprIn_mono_on hle01 v2Step hOrigR0 hOrig0,
    heapReach_mono_roots hR0ToCt
      (v2RMono hle01 hOrigR0),
    hPfx1, hPreCt,
    fun rc1 m2 ⟨lh1, ln1, ic1, ng1, ni1, lv1, rl1, rn1, np1, te1, nz1, par1, H2, ext2, td2, lctxN1,
      hpar1L, hnp1Le, hni1Le, hng1Le, hPres12, hRc1Ok, hTc2⟩ => ?_⟩
  have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) R0))))
    H1 H2 :=
    hPres12.2
  have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 :=
    lkHeapLeOn_reach_trans hle01 (hle12.anti fun p hp => heapReach_mono_roots hR0ToCt hp)
  have hPfx2 : LiveNameIn H2 ngPfx pfxNm := by
    have hne : ngPfx ≠ 0#64 := by
      cases pfxNm with
      | anonymous => rw [hPfx1]; decide
      | str _ _ => rcases hPfx1 with ⟨_, _, hc, _⟩; exact hc.1
      | num _ _ => rcases hPfx1 with ⟨_, _, hc, _⟩; exact hc.1
    exact liveNameIn_mono_on hle12 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx1
  have hextSt2 : ext2 st = some stCap :=
    (hPres12.1.2 st stCap stCap (Or.inr (Or.inr (Or.inr fun mX hmX => by
      obtain ⟨_, h1⟩ : ∃ R, (cell64 st rt ⋆ R) mX := by
        unfold v2IndTcOuterMem at hmX; exact ⟨_, by fperm hmX⟩
      exact sep_mem_of_left h1 fun _ => cell64_mem_base)))
      ⟨hextSt1, hstNe, Nat.le_refl _, by omega, hstFit⟩).1
  have hKeep02 : ∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
      ext0 q = some c → ext2 q = some c := fun q c hq ⟨hq0, hc16, hfit⟩ heq0 => by
    rcases hq with rfl | rfl | hq
    · exact (hPres12.1.2 q c c (Or.inl rfl)
        ⟨hKeep01 q c (Or.inl rfl) ⟨hq0, hc16, hfit⟩ heq0, hq0, Nat.le_refl _, hc16, hfit⟩).1
    · exact (hPres12.1.2 q c c (Or.inr (Or.inl rfl))
        ⟨hKeep01 q c (Or.inr (Or.inl rfl)) ⟨hq0, hc16, hfit⟩ heq0,
          hq0, Nat.le_refl _, hc16, hfit⟩).1
    · exact (hPres12.1.2 q c c (Or.inr (Or.inr (Or.inr fun mX hmX => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mF_actual ⋆ R) mX := by
          unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmX; dsimp only [F_ct] at hmX
          exact ⟨_, by fperm hmX⟩
        exact sep_mem_of_left h1 fun _ h => h ▸ hq)))
        ⟨hKeep01 q c (Or.inr (Or.inr hq)) ⟨hq0, hc16, hfit⟩ heq0,
          hq0, Nat.le_refl _, hc16, hfit⟩).1
  rcases hTc2 with ⟨_, _, _, hEnv2, hTc2', hAr2, hNg2, hLc2, hInv2, hSp2, _, hm2⟩
  have hInv2' : v2HeapInv H2 (bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2IndStBag minors0 indices0
      par1 0#64 0#64 np1 0#64 0#64 rn1 0#64 rl1 ic1 lv1 lh1 ngPfx) R0))) := by
    have hEq : bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2CtOwnedBag par1 np1 rn1 rl1 ic1 lv1 ngPfx) R0))) =
        bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2IndStBag minors0 indices0 par1 0#64 0#64 np1
          0#64 0#64 rn1 0#64 rl1 ic1 lv1 lh1 ngPfx) R0)) := by
      funext q; simp [v2CtOwnedBag, v2IndStBag, bagAdd, v2BagOfArrPrefix, v2BagOfOptPtr,
        bagEmpty]; omega
    exact hEq ▸ hInv2
  have hSp2' : v2ExtFramedSplit ext2 0#64 stRaw envRaw ed0 td2
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors lv1 ic1 rl1 0#64 rn1 nz1 0#32 0#32 0#32 0#32 0#32 0#32 te1 ⋆
        v2IndStCtxMem st lh1 ln1 pool ngPfx ng1 np1 ni1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
        v2IndStArrsMem st par1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
          stRaw ⋆
        region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) := by
    intro q c hq; rcases hSp2 q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right; intro mx hmx
      exact hF mx ((hCtPerm lh1 ln1 ic1 ng1 ni1 lv1 rl1 rn1 np1 te1 nz1 par1 mx).1 (by fperm hmx))
  have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H2, ext2) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors lv1 ic1 rl1 0#64 rn1 nz1 0#32 0#32 0#32 0#32 0#32 0#32 te1 ⋆
       v2IndStCtxMem st lh1 ln1 pool ngPfx ng1 np1 ni1 0#64 0#64 0#64 0#64 0#64 tmpFv0 ⋆
       v2IndStArrsMem st par1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
         stRaw ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) m2 := by
    unfold v2IndTcSliceMem at hm2
    obtain ⟨mA, mB, hu, hd, hmA, hmB⟩ := sep_iff.mp (by fperm hm2 :
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1 _ ⋆
       (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ td2.mem (H2, ext2) stRaw rt pool envRaw ⋆
        ed0.mem (H2, ext2) envRaw)) m2)
    have h1 := sep_iff.mpr ⟨mA, mB, hu, hd,
      (hCtPerm lh1 ln1 ic1 ng1 ni1 lv1 rl1 rn1 np1 te1 nz1 par1 mA).2 hmA, hmB⟩
    fperm h1
  have hSt2 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      lv1 ic1 rl1 0#64 rn1 nz1 0#32 0#32 0#32 0#32 0#32 0#32 te1
      lh1 ln1 ngPfx ng1 np1 ni1 0#64 0#64 0#64 0#64 0#64 tmpFv0
      par1 indices0 minors0 added0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H2 ext2 ed0 td2 m2 :=
    ⟨hextSt2, hpar1L, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
     by simp, by simp, by omega, by simp, fun k hk _ => by simp at hk, hle02, hKeep02,
     hEnv2, hTc2', hAr2, hNg2, hLc2, hInv2', hSp2', hm2'⟩
  have h23 := v2_ai_phases23_wp (decl := decl) hCheckFlags hCheckCtors hDeclInd hDeclRec hCheckRec
    hClean hDestroy
    hrtNe hstNe hcap4952 hstFit hnpLe hni1Le hlpsNodup hncEq hncLe (by simp at hng1Le; omega)
    hLps0 hLpsR0 hIndT0 hIndTR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0 hPfx2 hmFCall
    hRc1Ok hSt2 hQ
  dsimp only [v2AiPhases23Expr, v2AiPhases13Expr] at h23
  exact h23

#assert_std3 v2AiPhases23Expr
#assert_std3 v2_ai_phases23_wp
#assert_std3 v2_ai_phases13_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndPhases13
