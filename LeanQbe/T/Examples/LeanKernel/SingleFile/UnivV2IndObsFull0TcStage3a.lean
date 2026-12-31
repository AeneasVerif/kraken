/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Main
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeRecArg
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Base
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 3a: Direct `0`-TC-Hyp Stage-3 Telescope Walk
  (`SingleFile/UnivV2IndObsFull0TcStage3a`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Direct 1-pass `0`-TC-hyp compiled walk of Stage 3's inner constructor telescope
(`v2IndCtorTeleLoop` + `v2IndCtorAfterTele`) directly on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (ZERO `posEnv`, ZERO guard transfers!):

1. **`f0Stage3ParChainOk` & `f0PosWhnfAllFields`:**
   Stage-2→Stage-3 parameter-chain bridge + pure Layer-1 CIC WHNF-stability condition on
   `.const`/`.app` terminal field domains (`0` TC wrappers, `0` memory, NEVER assumes `IsPosField`).
2. **`f0_ctorAfterTele_err` & `f0_ctorAfterTele_ok`:**
   1-pass `v2IndCtorAfterTele` returning full `td.bag ∪ ed.bag ∪ Rkeep` `LkHeapLeOn` +
   `V2IndObsCtorChecked` + `V2IndObsEnvTableAligned`.
3. **`f0_tele_param_step` (`0` TC hyps!):**
   walks the compiled Stage-3 parameter-peeling step (`i < nparams`) via Wrapper 2
   (`v2IndFull0Tc_s3_tcIsDefEq_of_engine`) and `lk_expr_instantiate1` (alongside the
   after-telescope handlers `f0_ctorAfterTele_err` / `f0_ctorAfterTele_ok` above), preserving
   `v2IndFull0TcS3CacheReady plan`, `v2ObsLctxMatchesPlan plan`, `v2IndTcEngS3LctxOk`, and
   `td'.envVer = lkTcEnvVerTag envRaw ed.ver`.
   (`f0_tele_field_step` lives in `UnivV2IndObsFull0TcStage3b`, and `f0_ctorTele_walk` lives in
   `UnivV2IndObsFull0TcStage3c`.)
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
    throwError "SingleFile.UnivV2IndObsFull0TcStage3a leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3a

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundCtors
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsDischargePass5Base (v2Obs_p5_inst1_step)
open UnivV2IndObsCalleesCloseSafe UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2IndObsWireStage3a (v2ObsWire_array64_dom_eq)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort6Bound
  v2Sort7OrBareSort_of_sort6 v2Sort7OrBareSort_of_sort7)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open UnivV2IndObsFull0TcWrappers
open UnivV2IndObsFull0TcPosBase
open UnivV2IndObsFull0TcPosHasOcc
open UnivV2IndObsFull0TcPos
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Public Stage-3 Parameter-Chain Bridge & Layer-1 Field WHNF-Stability Predicate -/

public section

/-- Stage-2→Stage-3 parameter-chain & `v2IndTcEngNgenOk` bridge predicate: connects the live
parameter local-context linked list `lh'` built by Stage 1 directly to `v2IndTcEngS3LctxOk` and
the deterministic `s3PlanFull` pre-seeded FVar plan store! -/
@[expose] def f0Stage3ParChainOk (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv)
    (lps : List LkName) (H : LkHeapMap) (lctxN : List (BitVec 64)) (lh : BitVec 64)
    (parFids : List LkName) (parDomEs : List LkExpr) (Δpar : VLCtx) (ngIdx : BitVec 64)
    (td : LkDecodeTcStateData) : Prop :=
  v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δpar ∧
  (∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE →
    ∃ k, ∃ (hk : k < parFids.length) (hkd : k < parDomEs.length),
      id = parFids[k]'hk ∧ tyE = parDomEs[k]'hkd) ∧
  (∀ k (hk : k < parFids.length),
    ∃ n, parFids[k]'hk = .num lkKernelFreshName n ∧ n < ngIdx.toNat) ∧
  (∀ k (hkd : k < parDomEs.length),
    lkExprLC (parDomEs[k]'hkd) ∧
    v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) (parDomEs[k]'hkd)) ∧
  (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
    v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat)

/-- Pure Layer-1 CIC WHNF-stability condition across every constructor field domain of `lkIt.ctors`
(`0` TC wrappers, `0` memory, NEVER assumes `IsPosField`!).
- Vacuously true for ALL inductives with no `.const`/`.app` terminal field bodies (`False`, `True`,
  `PUnit.{u}`, `And`, `Or`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`).
- Unconditionally discharged by `v2IndFull0Tc_indApp_ne_forallE` on `MyNat` and `MyList.{u}`! -/
@[expose] def f0PosWhnfAllFields (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv)
    (lps parFids : List LkName) (vd0 : VInductDecl) (lkIt : LkInductiveType) : Prop :=
  ∀ c ∈ lkIt.ctors, ∀ (fi : Nat) (fids : List LkName) (un : LkName) (domE bdE : LkExpr)
    (bi : LkBinderInfo),
    fids.length = fi →
    (List.foldl (fun (acc : LkExpr) (fid : LkName) =>
        match acc with
        | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
        | x => x) (s3PlanPeelParams parFids c.type) fids) = .forallE un domE bdE bi →
    v2IndFull0TcPosWhnfOk budInd envInd lkenvTmp lps parFids vd0 domE fi

end

/-! ## 2. Full-Bag `v2IndCtorAfterTele` Walk (`f0_ctorAfterTele_err` & `f0_ctorAfterTele_ok`) -/

private theorem f0_leOn_trans {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans
    (h12.anti fun _ => heapReach_mono_roots fun q hq => by
      have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem f0_afterTele_restore {Γc : Env}
    {st rt pool envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur cs c0P tlP : BitVec 64} {te isImp hasPrj hasLE rc2 : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hDone : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext ed td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m') :
    let afterDec : Mem 64 → Prop := fun m3 =>
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
              onNext tl rc2)))) m3
    (if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m
     else afterDec m) := by
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext := v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
    (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  have hStep : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep)))) H H1 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed td lctxN Rkeep Fext m1 →
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
              onNext tl rc2)))) m1 := by
    intro H1 m1 hLe01 hPre1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, hLc1, hInv1, hSp1, _, hm1⟩ := hPre1
    have hLhNe : lh ≠ 0#64 := (v2_pos_lctx_live_info hLc1).1
    have hm1Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.mem (H1, ext) stRaw rt pool envRaw ⋆
         ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
      fperm hm1
    refine ⟨lh, _, by fperm hm1Sp, ⟨lh, _, by fperm hm1Sp, fun m2 hm2 => ?_⟩⟩
    refine ⟨ln, _, by fperm hm2, fun m3 hm3 => ?_⟩
    have hInvD : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag Rkeep)) lh) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag Rkeep)) lh =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rkeep)) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hLhNe, bagSingle]
        split <;> omega
      exact hEq ▸ hInv1
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fext mx →
        (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te Fext m0 → q ∈ m0) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_cell64_dom_eq (st + 168#64) lh sh (F := cell64 (st + 176#64) sn ⋆ cell64 st rt ⋆
          cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext) mx
          (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx
              fperm hmx) fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 176#64) ln sn (F := cell64 (st + 168#64) lh ⋆ cell64 st rt ⋆
            cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext) mA (by fperm hmA)
            fun mB hmB => h0 mB (by
              unfold v2IndTcOuterMem sfLocalCtxMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
    have hSp3 := v2Obs_extSplit_dom_eq hSp1 hDom
    have hFr3 : LkExtFramed ext (td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fext) :=
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSp3 q c hq
        mx (by fperm hmx)
    have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        (td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fext)) m3 := by
      unfold v2IndTcOuterMem sfLocalCtxMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm3
    refine ⟨_, hDec (rt, lh, ()) m3 _ _
      (v2HeapInv_dec hFr3 hInvD hm3' fun _ H4 m4 hLe14 _ hInv4 hm4 => ?_), fun _ _ h => h⟩
    have hLe04 := f0_leOn_trans hLe01 hLe14 (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
    have hWf4 : LkHeapWf H4 := hInv4.1.1
    have hSav4 : LiveLctxChainMemSafe H4 lctxNSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact liveLctxChainMemSafe_mono_on hLe04 (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)) (.cons hnin hc hent htl)
    have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H4 ext ed td Fext) m4 := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H4))
        (by fperm hm4 : (td.mem (H1, ext) stRaw rt pool envRaw ⋆ _) m4)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H4))
        (by fperm h1 : (ed.mem (H1, ext) envRaw ⋆ _) m4)
      unfold v2IndTcSliceMem; fperm h2
    have hPre4 : v2IndTcPre st rt pool envRaw stRaw sh sn te H4 ext ed td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest) Fext m4 :=
      ⟨b1, b2, b3,
       sfSafeEnvInv_preserve (KeepRaw := fun _ => True) b4
         (lkDecodePreservesOn_of_heapLeOn
           (hLe14.anti fun p hp => heapReach_mono_roots
             (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
           (fun _ _ _ h => h)) hWf4,
       sfSafeTcInv_preserve (KeepRaw := fun _ => True) b5
         (lkDecodePreservesOn_of_heapLeOn
           (hLe14.anti fun p hp => heapReach_mono_roots
             (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
           (fun _ _ _ h => h)),
       v2_pos_envRecArityOk_mono (R := bagEmpty) b4 b6 hWf4
         (hLe14.anti fun p hp => heapReach_mono_roots
           (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp),
       b7, hSav4, hInv4, hSp3,
       fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSp3 q c hq
         mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm4'⟩
    have hCs4 := lkTwoZoneCtor_monoOn hLe04.to_lkHeapMonoOn
      (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCsR)
      hCs
    have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4') hInv4.1.2.2.2.2.2.1
    have ⟨_, _, _, hGetTl⟩ := v2_ctor_obj_cell64 (rt := rt) hCs4 (k := 1) (by simp) (by simp)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = tlP ∧ mx = m4) hGet
      (hGetTl (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun tl mx ⟨htl, hmx⟩ => ?_
    cases htl; cases hmx; exact hDone H4 m4 hLe04 hPre4
  by_cases hcNe : cur ≠ 0#64
  · rw [ite_eq_left hcNe]
    exact ⟨_, v2_pos_dec_extra_step hDec hcNe hPre fun _ H1 m1 hLe01 hPre1 =>
      hStep H1 m1 (hLe01.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp) hPre1, fun _ _ h => h⟩
  · rw [ite_eq_right hcNe]
    have hc0 : cur = 0#64 := Classical.not_not.mp hcNe
    have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rkeep Fext m := by
      have hB : bagAdd (v2BagOfOptPtr cur) Rkeep = Rkeep := by
        funext q; simp only [hc0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
      exact hB ▸ hPre
    exact hStep H m (LkHeapLeOn.refl _ H) hPre0

public theorem f0_ctorAfterTele_err {Γc : Env}
    {st rt pool envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i cs c0P tlP : BitVec 64} {te isImp hasPrj hasLE rc0 : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hrcNe : rc0 ≠ 0#32)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hOnErr : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext ed td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc0 m') :
    v2IndCtorAfterTele Γc st rt sh sn
      (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
        onNext tl rc2) cur i rc0 m := by
  unfold v2IndCtorAfterTele; rw [ite_eq_right hrcNe]; dsimp only; rw [ite_eq_right hrcNe]
  exact f0_afterTele_restore hDec hGet hSav hCs hCsR hPre hOnErr

public theorem f0_ctorAfterTele_ok {Γc : Env} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i cs c0P tlP : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {params indices fields : List VExpr} {sorts : List VLevel} {resLvl : VLevel}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool} {Δ : VLCtx} {curE : LkExpr} {curV : VExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hPosCal : V2IndObsPosHelperCallees Γc)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hEqv : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hNd : lps.Nodup) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hCurNe : cur ≠ 0#64) (hCurLive : LiveExprIn H cur curE)
    (hArityEq : i.toNat = v2ForallArity lkC.type) (hiBd : i.toNat ≤ nparams.toNat + 64)
    (hIsKArity : isKB = true → v2ForallArity lkC.type ≤ nparams.toNat)
    (hFieldLen : nparams.toNat ≤ i.toNat → fields.length = i.toNat - nparams.toNat)
    (hSortsLen : sorts.length = fields.length)
    (hCtxEq : nparams.toNat ≤ i.toNat → Δ.toVCtx = fields.reverse ++ params.reverse)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : nparams.toNat ≤ i.toNat →
      ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
        Δ.lookupFVar (parFids[k]'hkf) = some (.bvar (fields.length + (nparams.toNat - 1 - k))))
    (hNoRecF : isRecB = false →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ f ∈ fields, vd0.hasIndOcc f = false)
    (hFieldUniv : ∀ j < fields.length, isImpredB = false →
      (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hFieldsWF : nparams.toNat ≤ i.toNat →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        let v := fun j => us.getD j 0
        V2IndObsCtorFieldsWFCastB (fun k => k ≤ 8)
          (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) vd0 (vd0.addIndTypes env)
          (fun _ _ _ _ _ _ => False) v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
          (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx curV A)
    (hCurTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ curE curV)
    (hFullTr : nparams.toNat ≤ i.toNat →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps .empty lkC.type
        (VExpr.foralls params (VExpr.foralls fields curV)))
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ic)
    (hParLive : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)))
    (hParR : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnErr : ∀ (rc2 : BitVec 32) (ta' : List (BitVec 64)) (H' : LkHeapMap) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext ed td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hOnOk : ∀ (vC : VInductCtor) (ta' : List (BitVec 64)) (H' : LkHeapMap) (m' : Mem 64),
      ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      V2IndObsCtorChecked (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
        params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext ed td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      V2IndObsEnvTableAligned m' ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      onNext tlP 0#32 m') :
    v2IndCtorAfterTele Γc st rt sh sn
      (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
        onNext tl rc2) cur i 0#32 m := by
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  have hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec := hPosCal.2.2.2.2.2.2.2.2.1
  unfold v2IndCtorAfterTele; dsimp only; rw [ite_eq_left rfl]
  refine ⟨nparams, _, by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases hlt : i.ult nparams = true
  · rw [ite_eq_left hlt, ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)]
    exact f0_afterTele_restore hDec hGet hSav hCs hCsR hPre fun H' m' hLe' hPre' =>
      hOnErr 13#32 ta H' m' (by decide) htaL hLe' hPre'
  · rw [ite_eq_right hlt, ite_eq_left rfl]
    have hGeNp : nparams.toNat ≤ i.toNat := by simp [BitVec.ult] at hlt; omega
    have hPre_ := hPre
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv0, b10, _, hm0⟩ := hPre_
    let Fva := td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      sfNameGenMem (st + 192#64) ngPfx ngCur ⋆
      v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
    have hTaDom : ∀ (ta' : List (BitVec 64)), ta'.length = 32 →
        ∀ q mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mA →
        (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m0 →
            q ∈ m0) → q ∈ mA := fun ta' hta'L q mA hmA h0 =>
      v2ObsWire_array64_dom_eq (arr := st + 2096#64) (xs := ta) (ys := ta')
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
          sfNameGenMem (st + 192#64) ngPfx ngCur ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) par ⋆
          v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F) (by omega) mA
        (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmA; fperm hmA) fun m0 hm0 =>
        h0 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
    have hFrVa : ∀ ta' : List (BitVec 64), ta'.length = 32 →
        LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆ Fva) :=
      fun ta' hta'L q c hq mx hmx =>
        v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
          (v2Obs_extSplit_dom_eq b10 (hTaDom ta' hta'L)) q c hq mx (by
            unfold v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hmx; fperm hmx)
    have hRall : ∀ p, HeapReach H (rcSupp Rkeep) p →
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))))) p := fun _ =>
      heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hCurRa : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep))))) cur := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega)
    refine v2Call1_mono (v2Obs_validApp_walk hPosCal hEqv hnpLe hniLe hparL htaL hFidsL hInv0
      hCurLive hCurRa hIc (hRall _ hIcR) hIndNm (hRall _ hIndNmR)
      (fun j hj hjl => ⟨hParLive j hj hjl (by omega), hRall _ (hParR j hj hjl)⟩)
      hFrVa (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0
                dsimp only [Fva]; fperm hm0))
      fun vid m2 ⟨⟨ta2, hta2L, hm2⟩, hvidR, hvidOk⟩ => ?_
    have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 :=
      ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv0, v2Obs_extSplit_dom_eq b10 (hTaDom ta2 hta2L),
       fun q c hq mx hmx => hFrVa ta2 hta2L q c hq mx (by
         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx
         dsimp only [Fva]; fperm hmx),
       by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          dsimp only [Fva] at hm2; fperm hm2⟩
    rcases hvidR with rfl | rfl | rfl
    · rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32), ite_eq_left rfl]
      exact f0_afterTele_restore hDec hGet hSav hCs hCsR hPre2 fun H' m' hLe' hPre' =>
        hOnErr 13#32 ta2 H' m' (by decide) hta2L hLe' hPre'
    · rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32),
        ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      obtain ⟨idxEs, hIdxELen, hCurEqApp, hIdxNoOcc⟩ := hvidOk rfl
      have hCurTrApp : TrExprS envInd lkenvTmp lps Δ
          (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
            (parFids.map LkExpr.fvar ++ idxEs)) curV := hCurEqApp ▸ hCurTr
      obtain ⟨fnV, allVs, hCurVEq, hAllL, hFnTr, hAllTr⟩ := v2Obs_trExprS_mkAppN_inv hCurTrApp
      have hFnEq : fnV = .const vIt0.name vd0.indLvls := by
        cases hFnTr with
        | const hl =>
          rw [v2Obs_lkLevelsToVLevels_params hNd] at hl; injection hl with hlEq; rw [← hlEq]; rfl
      have hTakeEq : allVs.take params.length = VExpr.bvars params.length fields.length := by
        apply List.ext_getElem (by rw [List.length_take, VExpr.bvars_length]
                                   rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]
                                   omega)
        intro j hj1 hj2
        have hjP : j < params.length := by rw [VExpr.bvars_length] at hj2; exact hj2
        have hTrJ := hAllTr j
          (by rw [List.length_append, List.length_map, hFidsL]; omega)
          (by rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega)
        rw [List.getElem_append_left (by simp [hFidsL]; omega), List.getElem_map] at hTrJ
        cases hTrJ with
        | fvar hlu =>
          rw [hParLu hGeNp j (by omega) (by omega)] at hlu; injection hlu with hbv
          rw [List.getElem_take, ← hbv]
          have hBv : ∀ (n off k : Nat) (hk : k < n),
              (VExpr.bvars n off)[k]'(by rw [VExpr.bvars_length]; exact hk) =
                .bvar (off + (n - 1 - k)) := by
            intro n; induction n with
            | zero => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
            | succ n ihn =>
              intro off k hk; cases k with
              | zero => simp [VExpr.bvars]
              | succ k' =>
                simp only [VExpr.bvars, List.getElem_cons_succ,
                  ihn off k' (Nat.lt_of_succ_lt_succ hk)]
                congr 1; omega
          rw [hBv params.length fields.length j hjP, hParLen]
      let idxVs := allVs.drop params.length
      have hIdxVLen : idxVs.length = indices.length := by
        dsimp only [idxVs]; rw [List.length_drop, hAllL, List.length_append, List.length_map,
          hFidsL, hParLen]; omega
      have hCurVEq' : curV = VExpr.apps (.const vIt0.name vd0.indLvls)
          (VExpr.bvars params.length fields.length ++ idxVs) := by
        rw [hCurVEq, hFnEq, ← hTakeEq, List.take_append_drop]
      have hIdxVNoOcc : ∀ idx ∈ idxVs, vd0.hasIndOcc idx = false := by
        intro idx hidx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
        have hjE : j < idxEs.length := by omega
        have hTrJ := hAllTr (params.length + j)
          (by rw [List.length_append, List.length_map, hFidsL, hParLen]; omega)
          (by rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega)
        rw [List.getElem_append_right (by rw [List.length_map, hFidsL, hParLen]; omega)] at hTrJ
        have hSub : params.length + j - (parFids.map LkExpr.fvar).length = j := by
          rw [List.length_map, hFidsL, hParLen]; omega
        simp only [hSub] at hTrJ
        exact v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
          (fun htr hno hpr => hProjNoOcc htr hno hpr) (v2Obs_lctxNoIndOcc_of_allLam hAllLam)
          (by simpa [idxVs, List.getElem_drop] using hTrJ)
          (hIdxNoOcc (idxEs[j]'hjE) (List.getElem_mem hjE))
      let vC : VInductCtor := ⟨lkNameToVName lkC.name, fields, sorts, idxVs⟩
      have hFullTr' : TrExprS envInd lkenv lps .empty lkC.type (vd0.ctorTypeExpr vIt0 vC) := by
        have h1 := v2Obs_trExprS_of_setAx (hFullTr hGeNp)
        rw [hCurVEq'] at h1
        simpa [VInductDecl.ctorTypeExpr, VInductDecl.numParams, vC, vd0, v2Obs_foralls_append]
          using h1
      exact f0_afterTele_restore hDec hGet hSav hCs hCsR hPre2 fun H' m' hLe' hPre' =>
        hOnOk vC ta2 H' m' hta2L hLe'
          ⟨rfl, fun hK => List.eq_nil_of_length_eq_zero (by
             dsimp only [vC]; have := hIsKArity hK; have := hFieldLen hGeNp; omega),
           hNoRecF, hIdxVNoOcc, hIdxVLen, hFieldUniv,
           fun us hl hok => by
             obtain ⟨hwf, A, hty⟩ := hFieldsWF hGeNp us hl hok
             rw [hCtxEq hGeNp, hCurVEq'] at hty; exact ⟨hwf, A, hty⟩,
           hFullTr', by omega, by omega⟩
          hPre' (v2Obs_al_of_tcPre hPre hPre' (hLe'.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl)
    · rw [ite_eq_left rfl]
      exact f0_afterTele_restore hDec hGet hSav hCs hCsR hPre2 fun H' m' hLe' hPre' =>
        hOnErr 15#32 ta2 H' m' (by decide) hta2L hLe' hPre'

/-! ## 3. Direct `0`-TC-Hyp Param Step (`f0_tele_param_step`) -/

private theorem f0_lctx_get_type_eq_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln fvP pnmP : BitVec 64} {te : BitVec 32} {fid : LkName}
    {tyE0 : LkExpr} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hGetTy : Γ.Has "lk_lctx_get_type" UnivV2SimpleIndSafeL1.lkLctxGetTypeSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hNd : v2ObsLctxNoDup H lctxN) (hFvarTy : v2ObsLctxFvarTy H lctxN fid tyE0)
    (hcFv : LkTwoZoneCtor H LkPersistMap.empty fvP 1 [pnmP]
      (scalarToBytes i64 (LkExpr.fvar fid).data))
    (hFid : LiveNameIn H pnmP fid)
    (hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      fvP) :
    v2Call1 Γ "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnmP, ())
      (fun pty m' => m' = m ∧ LiveExprIn H pty tyE0) m := by
  let Rfull := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hPre.2.2.2.2.2.2.2.2.1
  let Hsub := UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp Rfull)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp Rfull)) H Hsub := fun p o hp hH =>
    ⟨o, by unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart; rw [ite_eq_left hp]; exact hH,
     rfl, rfl, rfl, rfl⟩
  have hLeBack : LkHeapLeOn (fun _ => True) Hsub H := fun p o _ hS =>
    ⟨o, hSub.1 p o hS, rfl, rfl, rfl, rfl⟩
  have hWfSub : LkHeapWf Hsub := fun p o ho => by
    unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart at ho; split at ho
    · exact hPre.2.2.2.2.2.2.2.2.1.1.1 p o ho
    · cases ho
  have hLhSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rfull) lh :=
    pl_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 fun q hq => by simp only [Rfull, bagAdd]; omega
  have hLctxSub : LiveLctxChainMemSafe Hsub lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons h1 hc he' hr' =>
      exact liveLctxChainMemSafe_mono_on hLeP (heapClosed_reach H _)
        (hLhR (fun hEq => by subst hEq; exact absurd hc.2.1 (by decide))) (.cons h1 hc he' hr')
  have hFdFvar := v2Obs_lctxFindDeclFvar_ty (rt := rt) (lctx := st + 168#64) (lh := lh) (ln := ln)
    (lp := pool) (e := fvP) (X := fun _ _ _ _ => False) hPre.2.2.1 hLhSub hWfSub hSub.2.1
    hLctxSub (v2ObsLctxNoDup_mono hLeP hWfSub hPre.2.2.2.2.2.2.2.1 hLhR hNd)
    (v2ObsLctxFvarTy_mono hLeP hPre.2.2.2.2.2.2.2.1 hLhR hFvarTy)
    ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm
           unfold TypeChecker.LocalCtxProofs.lkLocalCtxMem; fperm hm⟩
    (liveExprIn_mono_on hLeP (heapClosed_reach H _) hFvR ⟨pnmP, hcFv, hFid⟩)
    (Q := fun (d, _) m1 => if d = 0#64 then False
      else lkCtorGetSpec (d, 3#32, ()) m1 (fun r m' => m' = m ∧ LiveExprIn H r.1 tyE0)
        (fun _ _ _ _ => False))
    fun dp ip fp up tp scD hdpNe hcD hTy => by
      dsimp only; rw [ite_eq_right hdpNe]
      have ⟨_, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 3) (by simp) (by simp)
      exact hGet (by decide) m hLhSub _ _
        ⟨rfl, liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hTy⟩
  dsimp only [TypeChecker.LocalCtxProofs.lkLctxFindDeclFvarSpec] at hFdFvar
  have hGuardNe : ¬ (st + 168#64 = 0#64 ∨ fvP = 0#64 ∨ isTaggedScalar fvP = true) := by
    intro h; rcases h with h | h | h
    · exact hPre.2.2.1 h
    · exact hcFv.1 h
    · rw [hcFv.2.1] at h; cases h
  rw [ite_eq_right hGuardNe] at hFdFvar
  rcases hFdFvar with ⟨hdr, _, hmH, hbr⟩
  obtain ⟨hdr0, _, htg0, _, _, hmH0⟩ := UnivTcCicEnvWpBase.liveCtor_sep hLh hcFv
  have hhdrEq : hdr = hdr0 := by
    have h1 := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 fvP hdr ▸ h) hmH
    have h2 := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 fvP hdr0 ▸ h)
      (by fperm hmH0 : (LeanObjHdr.bytesRep.atPtr fvP hdr0 ⋆ _) m)
    have hw := Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans
      (loadVal_cell64 (by fperm h2)))
    rw [← LeanObjHdr.fromWord_toWord hdr, hw, LeanObjHdr.fromWord_toWord hdr0]
  rw [hhdrEq, ite_eq_right (by have : hdr0.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htg0)
                               rw [this]; decide)] at hbr
  rcases hbr with ⟨pnm', _, hmPnm', hFind⟩
  have ⟨_, _, _, hGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcFv (k := 0) (by simp) (by simp)
  have hPnm0 := hGet0 (by decide) m hLh (fun r _ => r = (pnmP, ())) (fun _ _ _ _ => False) rfl
  rcases hPnm0 with ⟨v0, _, hm0', hEq0⟩
  have hv0 : v0 = pnmP := (Prod.mk.inj hEq0).1; rw [hv0] at hm0'
  have hpnmEq : pnm' = pnmP :=
    Option.some.inj ((loadVal_cell64 (by simpa using hmPnm')).symm.trans
      (loadVal_cell64 (by simpa using hm0')))
  rw [hpnmEq] at hFind
  refine ⟨_, hGetTy (st + 168#64, pnmP, ()) m _ _ ?_, fun _ _ h => h⟩
  have hMono : ∀ {P1 P2 : Post [i64]},
      TypeChecker.LocalCtxProofs.lkLctxFindDeclSpec (st + 168#64, pnmP, ()) m P1
        (fun _ _ _ _ => False) →
      (∀ r m1, P1 r m1 → P2 r m1) →
      TypeChecker.LocalCtxProofs.lkLctxFindDeclSpec (st + 168#64, pnmP, ()) m P2
        (fun _ _ _ _ => False) := by
    intro P1 P2 h1 imp; dsimp only [TypeChecker.LocalCtxProofs.lkLctxFindDeclSpec] at h1 ⊢
    by_cases h0 : st + 168#64 = 0#64 ∨ pnmP = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact imp _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢
      rcases h1 with ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, h6⟩
      exact ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, imp _ _ h6⟩
  dsimp only [UnivV2SimpleIndSafeL1.lkLctxGetTypeSpec]
  exact hMono hFind fun ⟨d, ⟨⟩⟩ m1 h1 => by
    by_cases hd0 : d = 0#64
    · rw [ite_eq_left hd0] at h1; exact False.elim h1
    · rw [ite_eq_right hd0] at h1 ⊢; exact h1

public theorem f0_tele_param_step
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budInd : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool}
    {st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx ngIdx nindices rl rn
      cur domP i : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {Δpar Δsub : VLCtx} {extL : List (Option LkName × VLocalDecl)}
    {unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo} {domV : VExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {onNext : BitVec 64 → Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hiLt : i.toNat < nparams.toNat) (hnpLe : nparams.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hparL : par.length = 16)
    (hFidsL : parFids.length = nparams.toNat)
    (hSpl : Δpar.entries = extL ++ Δsub.entries)
    (hExtLam : ∀ entry ∈ extL, ∃ f A, entry = (some f, .vlam A))
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur (.forallE unE domE bdE biE))
    (hDomPEq : ∀ unP dp bp sc, LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, dp, bp] sc →
      dp = domP)
    (hDomL : LiveExprIn H domP domE) (hDomLc : lkExprLC domE)
    (hDomNo : tcNoLitProjMData domE = true) (hDomNl : v2ObsExprNoLet domE = true)
    (hDomS6 : v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) domE)
    (hDomTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δsub domE domV)
    (hDomTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∃ u, u.eval (fun j => (List.replicate lps.length 1).getD j 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
          lps.length (fun j => (List.replicate lps.length 1).getD j 0) Δsub.toVCtx domV (.sort u))
    (hParI : LiveExprIn H (par[i.toNat]'(by omega)) (.fvar (parFids[i.toNat]'(by omega))) ∧
      v2FvarInLctx H lctxN (parFids[i.toNat]'(by omega)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[i.toNat]'(by omega)))
    (hParDomTr : ∀ ptyE, plan (parFids[i.toNat]'(by omega)) = some (.cdecl ptyE) →
      lkExprLC ptyE ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δsub ptyE domV)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN) (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN sh Δpar)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H envRaw ed lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hOnErr : ∀ (rcE : BitVec 32) (curX : BitVec 64) (teX : BitVec 32) (HX : LkHeapMap)
      (extX : AllocMap) (tdX : LkDecodeTcStateData) (mX : Mem 64), rcE ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H HX →
      v2IndTcPre st rt pool envRaw stRaw sh sn teX HX extX ed tdX lctxN
        (bagAdd (v2BagOfOptPtr curX) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      onDone curX i rcE mX)
    (hOnNxt : ∀ (nxt : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (m' : Mem 64), nxt ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      LiveExprIn H' nxt (bdE.instantiatePure 0 [.fvar (parFids[i.toNat]'(by omega))] false) →
      V2IndObsEnvTableAligned m' ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsLctxAllCdecl H' lctxN → v2ObsLctxFreshAt lkKernelFreshName ngIdx H' lctxN →
      v2ObsLctxNoDup H' lctxN →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H' lctxN sh Δpar →
      v2ObsLctxMatchesPlan plan H' lctxN →
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H' envRaw ed lctxN td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw sh sn 0#32 H' ext' ed td' lctxN
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext nxt m') :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2Rd64 (st + 272#64 + i * 8#64) (fun pi =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (pi, 0#32, ()) fun pnm =>
        v2Call1 Γc "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnm, ()) fun pty =>
          v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, domP, pty, ()) fun deq =>
            v2Rd32 (st + 164#64) fun te m7 =>
              if te ≠ 0#32 then onDone cur i te m7
              else if deq = 0#32 then onDone cur i 13#32 m7
              else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd =>
                v2Rd64 (st + 272#64 + i * 8#64) fun pi2 =>
                  v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pi2, ())
                    fun nxt =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) fun _ m10 =>
                      if nxt = 0#64 then onDone 0#64 i 15#32 m10 else onNext nxt m10) m7) m := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hGet := hL12.1.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hInst := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hLctxTy := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hiPar : i.toNat < par.length := by omega
  have hOffI : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
    congrArg (st + 272#64 + ·) (BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : i.toNat * 8 < 2 ^ 64)]))
  obtain ⟨Rpar, hP1, _⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hiPar 0#64
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  rw [hOffI]
  have hm0Par : (cell64 (st + 272#64 + BitVec.ofNat 64 (i.toNat * 8)) (par[i.toNat]'hiPar) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
       ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) sh sn pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆ Rpar ⋆
       array64 (st + 2096#64) ta ⋆
       v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m := by
    have h := hm0; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at h
    rw [hP1] at h; fperm h
  refine ⟨par[i.toNat]'hiPar, _, hm0Par, ?_⟩
  dsimp only
  obtain ⟨⟨pnmP, hcPi, hPnmL⟩, hPiIn, hPiR⟩ := hParI
  have ⟨ePnm, _, _, hGetPnm⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 0) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = pnmP ∧ mx = m) hGet
    (hGetPnm (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun pnm mx ⟨hpnmEq, hmx⟩ => ?_
  cases hpnmEq; cases hmx
  have hPnmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))))) pnmP :=
    TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hPiR) ePnm
  have hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))))) (par[i.toNat]'hiPar) :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hPiR
  obtain ⟨ptyE0, hPtyTy0⟩ := v2ObsWire_fvarInLctx_to_fvarTy hCd hPiIn
  have hGetTy1 : v2Call1 Γc "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnmP, ())
      (fun pty m' => m' = m ∧ ∃ ptyE, LiveExprIn H pty ptyE ∧
        HeapReach H (rcSupp (v2BagOfOptPtr sh)) pty) m :=
    ⟨_, v2_cc_lctx_get_type_step hLctxTy hPre hPnmL hPnmR hPiIn fun pty ptyE hL hR =>
      ⟨rfl, ptyE, hL, hR⟩, fun _ _ h => h⟩
  have hGetTy2 := f0_lctx_get_type_eq_step hLctxTy hPre hNdL hPtyTy0 hcPi hPnmL hFvR
  refine v2Call1_mono (v2Obs_call1_conj hConj hGetTy1 hGetTy2)
    fun pty m1 ⟨⟨hm1, ptyE, hPtyL, hPtyR⟩, ⟨_, hPtyL0⟩⟩ => ?_
  cases hm1
  have hPtyEq : ptyE = ptyE0 := liveExprIn_func hPre.2.2.2.2.2.2.2.2.1.1.1 hPtyL hPtyL0
  subst ptyE
  have hCurL' := hCurL; obtain ⟨_, domP0, bdP, hcCur, _, _, hBdL⟩ := hCurL'
  have hDomP0Eq : domP0 = domP := hDomPEq _ domP0 bdP _ hcCur; subst domP0
  have ⟨eDom, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 1) (by simp) (by simp)
  have ⟨eBd, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 2) (by simp) (by simp)
  have hCurR0 : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep)))) cur := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega)
  obtain ⟨hPtyS7, hPtyNo, hPtyNl⟩ := hLctxOk.2.2.2.2 _ _ hPtyTy0
  obtain ⟨hPtyLc, hPtyTrSub⟩ := hParDomTr ptyE0 (hMatchP _ _ hPtyTy0)
  have hΔEq : ({ entries := extL ++ Δsub.entries } : VLCtx) = Δpar := by
    cases Δpar; simpa using hSpl.symm
  have hDomTrW : TrExprS envInd lkenvTmp lps Δpar domE (domV.liftN extL.length 0) :=
    hΔEq ▸ v2ObsWire_trExprS_weaken_ext hEnv.2.2.2.2.1.1 (hSpl ▸ hLctxOk.1.2.1)
      hExtLam hDomLc hDomTr
  have hPtyTrW : TrExprS envInd lkenvTmp lps Δpar ptyE0 (domV.liftN extL.length 0) :=
    hΔEq ▸ v2ObsWire_trExprS_weaken_ext hEnv.2.2.2.2.1.1 (hSpl ▸ hLctxOk.1.2.1) hExtLam hPtyLc
      hPtyTrSub
  obtain ⟨u0, hu0Le, hDomTy0⟩ := hDomTy
  have hDomTyW : HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun j => (List.replicate lps.length 1).getD j 0) Δpar.toVCtx (domV.liftN extL.length 0)
      (.sort u0) :=
    hΔEq ▸ v2ObsWire_hasTypeCastB_weaken_ext hEnv.2.2.2.2.1.1
      (fun h => False.elim h) hExtLam hDomTy0
  have hDeqEng := v2IndFull0Tc_s3_tcIsDefEq_of_engine deps api hL2Sub ro rt pool hL1Le hB128
    hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hPre hAl hSlot hMeta hLctxOk hMatchP hRdy
    hDomL hDomNo hDomNl (TwoZoneReach.step hCurR0 eDom) hDomLc hDomTrW
    hPtyL hPtyNo hPtyNl
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPtyR)
    hPtyLc hPtyTrW
    (Or.inl ⟨v2Sort7OrBareSort_of_sort6 hDomS6, v2Sort7OrBareSort_of_sort7 hPtyS7⟩)
    (fun us _ hOkUs => by
      have hEq : us = List.replicate lps.length 1 := hOkUs; subst hEq
      exact ⟨u0, u0, hu0Le, hu0Le, hDomTyW, hDomTyW⟩)
  have hDeqVer := v2ObsWire_tcIsDefEq_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA hPre hDomL (TwoZoneReach.step hCurR0 eDom) hPtyL
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPtyR)
  have hDeqEng1 : v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, domP, pty, ())
      (fun deq m' => ∃ te' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw sh sn 0#64 te' H H' ext ext' ed td' lctxN
          (bagAdd (v2BagOfOptPtr cur) Rkeep)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' ∧
        (deq = 1#32 → te' = 0#32 ∧
          v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
            ed lctxN td')) m :=
    ⟨_, hDeqEng, fun ⟨_, ()⟩ _ ⟨te', H', ext', td', hp, h1⟩ =>
      ⟨te', H', ext', td', hp, fun hd => let ⟨a, b, _⟩ := h1 hd; ⟨a, b⟩⟩⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj hDeqEng1 hDeqVer)
    fun deq m2 ⟨⟨te2, H2, ext2, td2, hPost2, hDeqOk⟩, ⟨_, _, _, td2b, hPost2b, h01, hVer2⟩⟩ => ?_
  have hPre2 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep)
    (fun q => by simp only [Rkeep, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
    (v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2)
  have hLe02 := hPost2.1.2
  have hLe02S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H2 :=
    hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
  have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te2, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2, ?_⟩
  dsimp only
  by_cases hte2 : te2 ≠ 0#32
  · rw [ite_eq_left hte2]
    exact hOnErr te2 cur te2 H2 ext2 td2 m2 hte2 hLe02S hPre2
  · rw [ite_eq_right hte2]
    by_cases hdeq0 : deq = 0#32
    · rw [ite_eq_left hdeq0]
      exact hOnErr 13#32 cur te2 H2 ext2 td2 m2 (by decide) hLe02S hPre2
    · rw [ite_eq_right hdeq0]
      have hDeq1 : deq = 1#32 := h01.resolve_left hdeq0
      obtain ⟨hte0, hRdy2⟩ := hDeqOk hDeq1
      subst hte0
      have hTdVer2 : td2.envVer = lkTcEnvVerTag envRaw ed.ver :=
        (v2ObsWire_mem_tdEnvVer_eq
          (by have h := hPost2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)
          (by have h := hPost2b.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)).trans
          (hVer2 hDeq1)
      have hLh2 := lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hcCur2 := lkTwoZoneCtor_monoOn hLe02.to_lkHeapMonoOn hCurR0 hcCur
      have ⟨eBd2, _, _, hGetBd2⟩ :=
        v2_ctor_obj_cell64 (rt := rt) hcCur2 (k := 2) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = bdP ∧ mx = m2) hGet
        (hGetBd2 (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun bd mx ⟨hbdEq, hmx⟩ => ?_
      cases hbdEq; cases hmx
      have hm2Par : (cell64 (st + 272#64 + BitVec.ofNat 64 (i.toNat * 8)) (par[i.toNat]'hiPar) ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ td2.mem (H2, ext2) stRaw rt pool envRaw ⋆
           ed.mem (H2, ext2) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
           cell (t := i32) (st + 164#64) 0#32 ⋆ sfLocalCtxMem (st + 168#64) sh sn pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
           cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
           sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆ Rpar ⋆
           array64 (st + 2096#64) ta ⋆
           v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 := by
        have h := hm2; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at h
        rw [hP1] at h; fperm h
      refine ⟨par[i.toNat]'hiPar, _, hm2Par, ?_⟩
      dsimp only
      have hBdL2 : LiveExprIn H2 bdP bdE :=
        liveExprIn_mono_on hLe02 (heapClosed_reach H _) (TwoZoneReach.step hCurR0 eBd) hBdL
      have hCurR2 : HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))))) cur := TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
        omega)
      have hPiL2 : LiveExprIn H2 (par[i.toNat]'hiPar) (.fvar (parFids[i.toNat]'(by omega))) :=
        liveExprIn_mono_on hLe02S (heapClosed_reach H _)
          (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            hPiR) ⟨pnmP, hcPi, hPnmL⟩
      have hPiR2 : HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))))) (par[i.toNat]'hiPar) :=
        heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe02S.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) _ hPiR)
      refine ⟨_, v2Obs_p5_inst1_step hInst hPre2 hBdL2 (TwoZoneReach.step hCurR2 eBd2) hPiL2 hPiR2
        (fun nxt H3 m3 hLe23 hNxtL3 hPre3 => ?_), fun _ _ h => h⟩
      have hPre3Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr nxt) Rkeep)) (fun q => by simp only [bagAdd]; omega) hPre3
      refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre3Sw fun _ H4 m4 hLe34 hPre4 => ?_,
        fun _ _ h => h⟩
      have hLe24 := f0_leOn_trans hLe23 hLe34
        (R3 := bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rkeep)))
        (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega)
      have hLe04 := f0_leOn_trans hLe02 hLe24
        (R3 := bagAdd ed.bag Rkeep)
        (fun q => by simp only [Rkeep, bagAdd]; omega)
        (fun q => by simp only [Rkeep, bagAdd]; omega)
      have hWf4 := hPre4.2.2.2.2.2.2.2.2.1.1.1
      have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) sh :=
        pl_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 fun q hq => by simp only [Rkeep, bagAdd]; omega
      by_cases hnxt0 : nxt = 0#64
      · rw [ite_eq_left hnxt0]
        exact hOnErr 15#32 0#64 0#32 H4 ext2 td2 m4 (by decide) hLe04 (hnxt0 ▸ hPre4)
      · rw [ite_eq_right hnxt0]
        have hNxtL4 := liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hnxt0, bagSingle, ↓reduceIte]
          omega))
          (hNxtL3 hnxt0)
        exact hOnNxt nxt H4 ext2 td2 m4 hnxt0 hLe04 hNxtL4
          (v2Obs_al_of_tcPre hPre hPre4 (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hAl)
          (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hWf4 hLe04 hSlot)
          (v2Obs_lctxAllCdecl_mono hLe04 hPre.2.2.2.2.2.2.2.1 hShR0 hCd)
          (v2ObsLctxFreshAt_mono hLe04 hWf4 hPre.2.2.2.2.2.2.2.1 hShR0 (Nat.le_refl _) hFr)
          (v2ObsLctxNoDup_mono hLe04 hWf4 hPre.2.2.2.2.2.2.2.1 hShR0 hNdL)
          (pl_s3LctxOk_mono (R := bagAdd ed.bag Rkeep) hWf4
            (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLctxOk)
          (fun id tyE hTy => hMatchP id tyE (pl_lctxFvarTy_back hPre.2.2.2.2.2.2.2.1 hWf4 hShR0
            hLe04 hTy))
          (v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool) (R1 := Rkeep) hPlanWf hPlanS7
            hPre2.2.2.2.2.1 hPre2.2.2.2.2.2.2.2.1 hWf4 hLe24 hRdy2)
          hTdVer2 hPre4

#assert_std3 f0Stage3ParChainOk
#assert_std3 f0PosWhnfAllFields
#assert_std3 f0_ctorAfterTele_err
#assert_std3 f0_ctorAfterTele_ok
#assert_std3 f0_tele_param_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3a
