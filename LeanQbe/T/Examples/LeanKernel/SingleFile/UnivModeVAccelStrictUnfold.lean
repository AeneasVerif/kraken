/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictDispatch
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfoldCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Strict Self-Closed Mode-V `lk_sf_tc_unfold_definition` & Zero-Downgrade Master Bundle
(`SingleFile/UnivModeVAccelStrictUnfold`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) completion of the Wave-E6
Mode-V self-closure bridge, closing the LAST Mode-V (`cfg.base.hooks ≠ 0#64`) downgrade in
`SF-E5-TcStrictBridge`:

1. **`sfStrict_unfoldDef_modeV_selfClosed_full_sound`** &
   **`sfStrict_unfoldDef_modeV_selfClosed_sound`**: real compiled `lk_sf_tc_unfold_definition`
   (BOTH Plain `hooks = 0#64` AND Live Mode-V `hooks ≠ 0#64`!) directly inside
   `sfFullCompiledTcEnv Ψ` AND closed `725`-fn **`sfMasterTcCbClosedEnv ro Ψ`** (`0` mocks, `0`
   `Env.override`) returning **FULL `SfStrictTcInvHAt`** (`lkNameGenMem (st+24)` + `Fr.headPin`
   intact, **ZERO downgrade to `SfUnifiedTcInvAt`**!).
2. **`sfStrict_unfoldDef_modeV_selfClosed_owned_sound`** &
   **`sfStrict_unfoldDef_modeV_selfClosed_invH_sound`**: existential-`R` **`SfStrictTcOwned` /
   `SfStrictTcInvH`** companions directly inside closed `725`-fn **`sfMasterTcCbClosedEnv ro Ψ`**!
3. **`SfStrictModeVAllClosedBundle`** & **`sfStrict_modeV_allClosed_masterCbClosed_certified`**:
   unified zero-downgrade `725`-fn certificate joining `SfStrictAll47Discharged`, self-closed
   Mode-V `lk_tc_accel_dispatch`, self-closed Mode-V `lk_sf_tc_unfold_definition`, `EnvSub` into
   `sfMasterTcCbClosedEnv ro Ψ`, AND closed `725`-fn `Func.wpRoInd` soundness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (sameRegionsGeom_refl)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (lkLiveHeapInv_extract_expr_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf lkLiveObjAt_ne_of_fresh lkHeapTcWf_of_fresh_insert)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_unpack_mh lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
   lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkExprMkAppData_eq_app_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveExpr_objTag_ctor liveExpr_ptr_props liveExpr_appSpine)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
  (SfUnifiedUnfoldCoreSpec SfUnifiedUnfoldDefSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rcSupp_sub_add1 heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkExtFramed_union)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (SfAssemblyFrame sfAssemblyCore_compiledCalleeEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
  (sfFullCompiledTcEnv sfAssemblyCore_lift_full)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
  (sfMasterTcCbClosedEnv sfMasterTcCbMod sfMasterBotRemEnv sfFullCompiledTcEnv_sub_master
   sfMasterTcCbEnv_sound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
  (sfStrict_setErr_ext_spec sfStrict_dec_core_spec sfStrict_lk_inc_spec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3 (SfStrictPolyInstBridge)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
  (SfStrictAll47Discharged sfStrict_all47_discharged_of_fullCompiled sfStrict_lift_masterCbClosed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictDispatch
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfoldCore
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVAccelStrictUnfold leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)

/-! ## 1. Strict App-Spine Rebuild Helpers (`SfStrictTcInvHAt → SfStrictTcInvHAt`) -/

private theorem mv_applyRevArgs_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt Δ lps k}
    {raw : BitVec 64} {Fr' : SfAssemblyFrame} {R : BitVec 64 → Nat}
    (revP : List (BitVec 64)) (revE : List LkExpr) (hlen : revP.length = revE.length)
    (hArrInF : ∀ m, Fr'.tcFr.mem m → ∃ Fr0, (array64 raw revP ⋆ Fr0) m) :
    ∀ (rem : Nat) (_hrem : rem ≤ revP.length) (H : LkHeapMap) (cur : BitVec 64) (curE : LkExpr)
      (m : Mem 64) (Q : Post t1),
      SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R cur) Fr' Δ lps k m →
      LiveExprIn H cur curE →
      (∀ i (hi : i < revP.length) (hi' : i < revE.length),
        LiveExprIn H (revP[i]'hi) (revE[i]'hi') ∧ sfRcReach cfg H R (revP[i]'hi)) →
      (∀ out H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if out = 0#64 then R else rcAdd1 R out) Fr' Δ lps k m' →
        (out ≠ 0#64 → LiveExprIn H' out (lkMkAppSpine curE (revE.take rem).reverse)) →
        Q (out, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.base.rt raw rem cur Q m := by
  intro rem; induction rem with
  | zero =>
    intro _ H cur curE m Q hm hcur _ hQ
    have hcurNe : cur ≠ 0#64 := (liveExpr_ptr_props hcur).1
    exact hQ cur H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_right hcurNe]; exact hm)
      fun _ => by simpa [lkMkAppSpine] using hcur
  | succ r ih =>
    intro hrem H cur curE m Q hm hcur hArgs hQ
    have hrLt : r < revP.length := by omega
    have hrLtE : r < revE.length := by omega
    let arg := revP[r]'hrLt; let argE := revE[r]'hrLtE
    have hargLive : LiveExprIn H arg argE := (hArgs r hrLt hrLtE).1
    have hspArr : ∃ Fsp, (array64 raw revP ⋆ Fsp) m := by
      rcases hm with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
      obtain ⟨mF, mR, hu, hd, hF, hR⟩ := sep_iff.mp (by fperm hmem : (Fr'.tcFr.mem ⋆ _) m)
      obtain ⟨Fr0, hA⟩ := hArrInF mF hF
      exact ⟨Fr0 ⋆ Eq mR, by have h := sep_iff.mpr ⟨mF, mR, hu, hd, hA, rfl⟩; fperm h⟩
    obtain ⟨Fsp, hsp⟩ := hspArr
    rw [array64_focus raw revP hrLt, Nat.mul_comm 8 r] at hsp
    refine ⟨arg, _, by fperm hsp, ?_⟩
    refine sfStrict_lk_inc_spec hm (liveExprIn_liveObjAtH hargLive) fun m1 he1 hm1 => ?_
    let H1 := H.incAtN arg 1; have hle1 := he1.1
    have hinv1 := hm1.to_liveHeapInv
    obtain ⟨fHdr, Rf, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hcur)
    obtain ⟨aHdr, Ra, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hargLive)
    rcases hm1 with ⟨⟨hFr1, dyn1, cs1, R_pin1, ngPfx1, ngIdx1, pfxNm1, hdisj1, hSt1, hcs1, hfl1,
      hcompat1, hndV1, hch1, hlp1, hrlp1, hng1, hmem1⟩, hp1⟩
    have hM1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn1.head ⋆ R1) m1 := by
      unfold lkTypeCheckerMem lkLocalCtxMem at hmem1; exact ⟨_, by fperm hmem1⟩
    let Frest1 : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn1.head dyn1.numIdx cfg.base.pool
        cfg.base.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err dyn1.pad dyn1.d1
        dyn1.d2 dyn1.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx1 ngIdx1 ⋆
      cs1.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H1 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr'.tcFr.mem
    obtain ⟨regs1, live1, rm1, R1, hmU1, _, hKeep1, hIns1⟩ :=
      lkTwoZoneExt_unpack_mh (by dsimp only [Frest1]; fperm hmem1 :
        (LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
          (allocMapUnion cs1.bufLive Fr'.tcFr.allocs) ⋆ Frest1) m1)
    have hfpRc0 : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) := by
      rcases hm with ⟨⟨_, _, _, _, _, _, _, _, hSt0, _⟩, _⟩
      have h := liveFootprint_reach hSt0.2.1 (R := rcSupp (rcFull cfg.R_env R)) fun q hq =>
        hSt0.2.2.2.2.2.2.2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
                                 unfold rcAdd1; omega)
      exact ⟨h.2, h.1⟩
    refine ⟨fHdr, aHdr, curE.data, argE.data, regs1, live1, rm1, R1, ⟨Rf, hmF⟩, ⟨Ra, hmA⟩, hmU1,
      fun m1' _ hm1' => ?_,
      fun nxt m2 ⟨regs2, cap2, hgeom2, hnx0, hnxAl, hnxNs, h32le, hcapAc2, hnone2, hm2⟩ => ?_⟩
    · have hm1Ext := hKeep1 regs1 m1' (sameRegionsGeom_refl regs1) hm1'
      have hswap : rcAdd1 (rcAdd1 R cur) arg = rcAdd1 (rcAdd1 R arg) cur := by
        funext q; unfold rcAdd1; omega
      have hInv1' : SfStrictTcInvHAt cfg Ψ fvSt H1 (rcAdd1 (rcAdd1 R arg) cur) Fr' Δ lps k m1' :=
        ⟨⟨hFr1, dyn1, cs1, R_pin1, ngPfx1, ngIdx1, pfxNm1, hdisj1, hswap ▸ hSt1, hcs1, hfl1,
          hcompat1, hndV1, hch1, hlp1, hrlp1, hng1, by dsimp only [Frest1] at hm1Ext; fperm hm1Ext⟩,
         sfModeV_headPin_of_headEq hp1 hM1 (by dsimp only [Frest1] at hm1Ext
                                               unfold lkTypeCheckerMem lkLocalCtxMem at hm1Ext
                                               exact ⟨_, by fperm hm1Ext⟩)⟩
      refine sfStrict_dec_core_spec hInv1' fun _ H2 m2 hle12 hm2 => ?_
      have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
        hle1.to_on.trans (hle12.anti fun p hp =>
          heapReach_mono_root (fun q hq => by
            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega) p
            (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle1.to_on
              (fun _ h => TwoZoneReach.root h) p hp))
      refine sfStrict_dec_core_spec hm2 fun _ H3 m3 hle23 hm3 => ?_
      have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
        hle02.trans (hle23.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle02
          fun _ hp => TwoZoneReach.root hp))
      exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
    · dsimp only; rw [ite_eq_right hnx0]
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 5 2 8, cap := cap2
          pay := .ctor [cur, arg] (scalarToBytes i64 (LkExpr.app curE argE).data) }
      have hcapLe2 : cap2 ≤ 2 ^ 64 := by rw [hcapAc2]; decide
      have hwfP : eo.pay.Wf eo.hdr cap2 := by
        dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
        exact ⟨by decide, by simp, by simp,
          by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe2⟩
      have hm2' : (MultiHeapInv cfg.base.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.base.rt
            { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt eo.hdr ⋆ eo.pay.atPtr nxt cap2 ⋆ R1) m2 := by
        dsimp only [eo, LkObjPayload.atPtr]
        rw [array64_cons, array64_cons, array64_nil, sep_emp,
          show nxt + 8#64 + 8 = nxt + 16#64 by rw [BitVec.add_assoc]; rfl]
        simp only [List.length_cons, List.length_nil, scalarToBytes_length]
        rw [← lkExprMkAppData_eq_app_data curE argE]
        change (MultiHeapInv cfg.base.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.base.rt
            { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt (lkMkCtorHdr 5 2 8) ⋆
          ((cell64 (nxt + 8#64) cur ⋆ cell64 (nxt + 16#64) arg) ⋆
           cell64 (nxt + 24#64) (lkExprMkAppData curE.data argE.data) ⋆
           region (nxt + 32#64) (cap2 - 32)) ⋆ R1) m2
        fperm hm2
      obtain ⟨hH1nxNone, hm2Ext⟩ := hIns1 nxt cap2 regs2 m2 eo.hdr eo.pay hgeom2 hnx0 hnxAl hnxNs
        (by dsimp only [eo, lkMkCtorHdr]; decide) hnone2 hwfP rfl hm2'
      let H2 := H1.insert nxt eo
      have hle12 : H1 ⊆_heap H2 := lkHeapLe_of_alloc (obj := eo) hH1nxNone
      have hle02 : H ⊆_heap H2 := hle1.trans hle12
      have hcurLive1 := liveExprIn_mono hle1 hcur
      have hargLive1 := liveExprIn_mono hle1 hargLive
      have hwf2 : LkHeapWf H2 := fun q o hq => by
        by_cases hqn : q = nxt
        · subst hqn; exact ⟨hnx0, hnxNs⟩
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hSt1.1 q o hq
      have hnd2 : LkHeapNoDanglingH H2 := fun q o hq c hc => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | rfl
          · exact lkLiveObjAtH_mono_on hle12 trivial (liveExprIn_liveObjAtH hcurLive1)
          · exact lkLiveObjAtH_mono_on hle12 trivial (liveExprIn_liveObjAtH hargLive1)
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact lkLiveObjAtH_mono_on hle12 trivial (hSt1.2.1 q o hq c hc)
      have htc2 : LkHeapTcWf cfg.base.M H2 := by
        refine lkHeapTcWf_of_fresh_insert hSt1.2.2.1 hH1nxNone hnx0 hnxNs
          (fun _ _ _ _ _ h => by cases h) (fun c hc => ?_) (fun ex hex => ?_)
        · simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact liveExprIn_liveObjAtH hcurLive1
          · exact liveExprIn_liveObjAtH hargLive1
        · have htag5 : ∀ t objs sc, LkTwoZoneCtor H2 LkPersistMap.empty nxt t objs sc → t = 5 :=
            fun _ _ _ ⟨_, _, h⟩ => by
              rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp', _⟩
              · simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
                rw [← htg]; rfl
              · cases hp'
          cases ex with
          | app f a =>
            rcases hex with ⟨fp, ap, hcApp, hf, ha⟩
            rcases hcApp with ⟨_, _, ⟨o, ho, _, _, hp'⟩ | ⟨_, hp', _⟩⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              dsimp only [eo] at hp'; injection hp' with hOb _; injection hOb with h1 htl
              injection htl with h2; subst h1; subst h2
              have hfEq := liveExprIn_func hwf2 hf (liveExprIn_mono hle02 hcur)
              have haEq := liveExprIn_func hwf2 ha (liveExprIn_mono hle02 hargLive)
              rw [hfEq, haEq]
              exact ⟨Nat.zero_le _, ⟨(hSt1.2.2.1.2.2 cur curE hcurLive1).2,
                (hSt1.2.2.1.2.2 arg argE hargLive1).2⟩⟩
            · cases hp'
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
          | mdata _ _ =>
            rcases hex with ⟨_, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
          | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
            rcases hex with ⟨_, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
          | letE _ _ _ _ _ =>
            rcases hex with ⟨_, _, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
      have hmpz2 : UnivTcWhnfDeepWpBase.LkHeapMpzWf H2 := fun q o a s d ls c hq hpay => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; cases hpay
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact hSt1.2.2.2.1 q o a s d ls c hq hpay
      have hmpzB2 : LkHeapMpzBoundWf H2 := fun q o a s d ls c hq hpay => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; cases hpay
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact hSt1.2.2.2.2.1 q o a s d ls c hq hpay
      have hcs02 : ∀ q o, H2 q = some o → LkObjCsSzWf o := fun q o hq => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; intro objs sc hpay; cases hpay; dsimp only [eo, lkMkCtorHdr]
          simp only [List.length_cons, List.length_nil, scalarToBytes_length]
          exact ⟨by decide, by rw [hcapAc2]; decide⟩
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hSt1.2.2.2.2.2.1 q o hq
      let R_tot : BitVec 64 → Nat :=
        fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
          rcFull cfg.R_env R q
      have hsum1 :
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
            rcFull cfg.R_env (rcAdd1 (rcAdd1 R cur) arg) q) = rcAdd1 (rcAdd1 R_tot cur) arg := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      have hsum2 :
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
            rcFull cfg.R_env (rcAdd1 R nxt) q) = rcAdd1 R_tot nxt := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      obtain ⟨addrs1, hacc1⟩ := hSt1.2.2.2.2.2.2.1
      have hRtotLive1 : ∀ q, rcSupp R_tot q → LkLiveObjAtH H1 q := fun q hq =>
        hSt1.2.2.2.2.2.2.2 q (hsum1.symm ▸ rcSupp_sub_add1 (rcAdd1 R_tot cur) arg q
          (rcSupp_sub_add1 R_tot cur q hq))
      have hcurNeNx : cur ≠ nxt :=
        lkLiveObjAt_ne_of_fresh hH1nxNone hnx0 hnxNs (liveExprIn_liveObjAtH hcurLive1)
      have hargNeNx : arg ≠ nxt :=
        lkLiveObjAt_ne_of_fresh hH1nxNone hnx0 hnxNs (liveExprIn_liveObjAtH hargLive1)
      have hrc2 : LkRcInv H2 (rcAdd1 R_tot nxt) :=
        ⟨nxt :: addrs1, lkRcAcc_alloc_steal2 (hsum1 ▸ hacc1) hSt1.2.1 hRtotLive1 hnx0 hnxNs
          hH1nxNone rfl rfl hcurNeNx hargNeNx⟩
      have hRlive2 : ∀ q, rcSupp (rcAdd1 R_tot nxt) q → LkLiveObjAtH H2 q := fun q hq => by
        unfold rcSupp rcAdd1 at hq; by_cases hqn : q = nxt
        · subst hqn; exact Or.inr (Or.inr ⟨eo, by simp [H2, LkHeapMap.insert]⟩)
        · rw [ite_eq_right hqn, Nat.add_zero] at hq
          exact lkLiveObjAtH_mono_on hle12 trivial (hRtotLive1 q hq)
      have hSt2 : LkAlgRcState cfg.base.M H2
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
            rcFull cfg.R_env (rcAdd1 R nxt) q) :=
        ⟨hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02, hsum2.symm ▸ hrc2, hsum2.symm ▸ hRlive2⟩
      have hcs2 := sfUnifiedCachesWf_mono_on hSt1.2.1
        (fun q hq => hRtotLive1 q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega))
        hle12.to_on hcs1
      have hRpinEnv1 : ∀ q, rcSupp (fun r => R_pin1 r + cfg.R_env r) q → LkLiveObjAtH H1 q :=
        fun q hq => hRtotLive1 q (by
          unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega)
      have hm2Inv : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R nxt) Fr' Δ lps k m2 :=
        sfModeV_repack_mono_cs hFr1 hdisj1 hle12 hSt1.2.1 hSt2 hRpinEnv1 hcs2 hfl1 hcompat1 hndV1
          hch1 hlp1 hrlp1 hng1 hp1 hM1 (by dsimp only [Frest1] at hm2Ext; fperm hm2Ext)
      have hnxtLive : LiveExprIn H2 nxt (.app curE argE) :=
        ⟨cur, arg,
         ⟨hnx0, hnxNs, Or.inl ⟨eo, by simp [H2, LkHeapMap.insert],
            by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩,
         liveExprIn_mono hle02 hcur, liveExprIn_mono hle02 hargLive⟩
      have hArgs2 : ∀ i (hi : i < revP.length) (hi' : i < revE.length),
          LiveExprIn H2 (revP[i]'hi) (revE[i]'hi') ∧ sfRcReach cfg H2 R (revP[i]'hi) :=
        fun i hi hi' =>
          ⟨liveExprIn_mono hle02 (hArgs i hi hi').1,
           UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle02.to_on
             (fun _ h => TwoZoneReach.root h) _ (hArgs i hi hi').2⟩
      refine ih (by omega) H2 nxt (.app curE argE) m2 Q hm2Inv hnxtLive hArgs2
        fun out H3 m3 hle23 hm3 hout => ?_
      have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
        hle02.to_on.trans (hle23.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0
          hle02.to_on fun _ hp => TwoZoneReach.root hp))
      exact hQ out H3 m3 hle03 hm3 fun ho0 => by
        have htk : (revE.take (r + 1)).reverse = argE :: (revE.take r).reverse := by
          rw [List.take_succ_eq_append_getElem hrLtE, List.reverse_append]; simp [argE]
        rw [htk]; simpa [lkMkAppSpine] using hout ho0

private theorem mv_unfoldAppSpine_afterCore_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt}
    {H0 H2 : LkHeapMap} {R : BitVec 64 → Nat} {Fr : SfAssemblyFrame}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {e f : BitVec 64} {eE fnE fE : LkExpr}
    {e' Aty : VExpr} {revE : List LkExpr} {m2 : Mem 64} {Q : Post t1}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hnd0 : LkHeapNoDanglingH H0)
    (hRlive0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H0 p)
    (hm2 : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R f) Fr Δ lps k m2)
    (hle02 : LkHeapLeOn (sfRcReach cfg H0 R) H0 H2)
    (he2 : LiveExprIn H2 e eE) (heReach2 : sfRcReach cfg H2 R e)
    (hfLive : LiveExprIn H2 f fE) (hlcF : UnivTcFullCicBase.lkExprLC fE)
    (hna : ∀ x y, fnE ≠ .app x y) (hspEq : eE = lkMkAppSpine fnE revE.reverse)
    (hrevSmall : revE.length < 2 ^ 64)
    (hargsOk : ∀ a ∈ revE, UnivTcFullCicBase.lkExprLC a ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ a)
    (htr : TrExprS env lkenv lps Δ eE e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hfSem : ∀ fn0' B, TrExprS env lkenv lps Δ fnE fn0' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx fn0' B →
      ∃ fn1', TrExprCohSub InBound bud env oc lkenv lps v Δ fE ∧
        TrExprS env lkenv lps Δ fE fn1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx fn0' fn1' B)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H0 R) H0 H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
      if ret = 0#64 then
        lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
        lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
        lkCps lkDecExtCoreSpec (cfg.base.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
      else
        lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (cfg.base.rt, f, data, sz, ())
          (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
    lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
      if n = 0#64 then cont 0#64 0#64 e m3
      else lkCps lkTcU64VecAllocSpec (cfg.base.rt, 0#64, n, ()) (fun (raw, ()) m4 =>
        if raw = 0#64 then cont 0#64 0#64 0#64 m4
        else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
          cont raw n hd m5) m4) m3) m2 := by
  intro cont
  have hfpRc0 : UnivTcWhnfDeepWpBase.LiveFootprint H0 (sfRcReach cfg H0 R) :=
    let h := liveFootprint_reach hnd0 hRlive0; ⟨h.2, h.1⟩
  have lift02 : ∀ {H3}, LkHeapLeOn (sfRcReach cfg H2 R) H2 H3 →
      LkHeapLeOn (sfRcReach cfg H0 R) H0 H3 := fun hle23 =>
    hle02.trans (hle23.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle02
      fun _ hp => TwoZoneReach.root hp))
  have hOomCont : ∀ m3, SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R f) Fr Δ lps k m3 →
      cont 0#64 0#64 0#64 m3 := by
    intro m3 hm3; dsimp only [cont]; rw [ite_eq_left rfl]
    refine sfStrict_setErr_ext_spec hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun H3 m4 he23 hm4 => ?_
    dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine sfStrict_dec_core_spec hm4 fun _ H4 m5 hle34 hm5 => ?_
    exact hQ 0#64 H4 m5 (lift02 (he23.1.to_on.trans (hle34.anti fun p hp => by
      have hfp2 : UnivTcWhnfDeepWpBase.LiveFootprint H2 (sfRcReach cfg H2 R) := by
        rcases hm2 with ⟨⟨_, _, _, _, _, _, _, _, hSt2, _⟩, _⟩
        have h := liveFootprint_reach hSt2.2.1 (R := rcSupp (rcFull cfg.R_env R)) fun q hq =>
          hSt2.2.2.2.2.2.2.2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
                                   unfold rcAdd1; omega)
        exact ⟨h.2, h.1⟩
      exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfp2 he23.1.to_on
        (fun _ h => TwoZoneReach.root h) p hp)))
      (by rw [ite_eq_left rfl]; exact hm5) fun h => absurd rfl h
  obtain ⟨_, fn2, revP2, revE2, hna2, _, hlen2, _, hspEq2, hspMem2, _⟩ :=
    liveExpr_appSpine hm2.to_liveHeapInv he2
  have hfnEq := sfModeV_lkMkAppSpine_inj fn2 fnE revE2 revE hna2 hna (hspEq2.symm.trans hspEq)
  have hnLt64 : revP2.length < 2 ^ 64 := by rw [hlen2, hfnEq.2]; exact hrevSmall
  refine ⟨_, revP2.length, hspMem2, ?_⟩; dsimp only
  by_cases hn0 : BitVec.ofNat 64 revP2.length = 0#64
  · rw [ite_eq_left hn0]; dsimp only [cont]; rw [ite_eq_right (liveExpr_ptr_props he2).1]
    have hlen0 : revP2.length = 0 := by
      have h := congrArg BitVec.toNat hn0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h; exact h
    have hrevNil : revE = [] := by
      rw [← hfnEq.2]; cases revE2 with | nil => rfl | cons _ _ => simp [hlen2] at hlen0
    dsimp only [lkCps, lkApplyRevArgsLiveSpec]
    refine ⟨by decide, ?_⟩
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [lkApplyRevArgsLiveLoop]
    have hfNe : f ≠ 0#64 := (liveExpr_ptr_props hfLive).1
    rw [ite_eq_right hfNe]; dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine sfModeV_dec_scalar1_spec hm2 fun _ m3 hm3 =>
      hQ f H2 m3 hle02 (by rw [ite_eq_right hfNe]; exact hm3) fun _ => ?_
    have htrFn : TrExprS env lkenv lps Δ fnE e' := by
      have heq : eE = fnE := by simpa [hrevNil, lkMkAppSpine] using hspEq
      rw [← heq]; exact htr
    obtain ⟨r', hcohR, hrTr, hdef⟩ := hfSem e' Aty htrFn heT
    exact ⟨r', ⟨fE, hfLive, hlcF, hcohR, hrTr⟩, hdef⟩
  · rw [ite_eq_right hn0]; dsimp only [lkCps, lkTcU64VecAllocSpec]
    by_cases hBig : (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 revP2.length) = true
    · rw [ite_eq_left hBig, ite_eq_left rfl]; exact hOomCont m2 hm2
    · rw [ite_eq_right hBig, ite_eq_left rfl]
      have hnLe : revP2.length ≤ 0x01000000 := by
        have hlt : ¬ ((0x01000000#64 : BitVec 64).toNat <
            (BitVec.ofNat 64 revP2.length).toNat) := fun h => by
          apply hBig; unfold BitVec.ult; exact decide_eq_true h
        rw [show (BitVec.ofNat 64 revP2.length).toNat = revP2.length from by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]] at hlt
        have : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := rfl; omega
      have hnPos : 0 < revP2.length := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [h0])
      rcases hm2 with ⟨⟨hFr2, dyn2, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, hdisj2, hSt2, hcs2, hfl2,
        hcompat2, hndV2, hch2, hlp2, hrlp2, hng2, hmem2⟩, hp2⟩
      have hM2 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn2.head ⋆ R1) m2 := by
        unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; exact ⟨_, by fperm hmem2⟩
      let Fr2 : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn2.head dyn2.numIdx cfg.base.pool
          cfg.base.defSafety dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad
          dyn2.d1 dyn2.d2 dyn2.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx2 ngIdx2 ⋆
        cs2.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H2 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
      refine lkTwoZoneExt_malloc_buf (by dsimp only [Fr2]; fperm hmem2 :
        (LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty
          (allocMapUnion cs2.bufLive Fr.tcFr.allocs) ⋆ Fr2) m2) fun raw m3 hres => ?_
      dsimp only
      rcases hres with ⟨rfl, hm3⟩ |
        ⟨capRaw, hrawNe, _, hszLe, _, _, _, _, hrawNone, _, hm3⟩
      · rw [ite_eq_left rfl]
        exact hOomCont m3 ⟨⟨hFr2, dyn2, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, hdisj2, hSt2, hcs2,
          hfl2, hcompat2, hndV2, hch2, hlp2, hrlp2, hng2, by dsimp only [Fr2] at hm3; fperm hm3⟩,
          sfModeV_headPin_of_headEq hp2 hM2 (by dsimp only [Fr2] at hm3
                                                unfold lkTypeCheckerMem lkLocalCtxMem at hm3
                                                exact ⟨_, by fperm hm3⟩)⟩
      · rw [ite_eq_right hrawNe]
        have hmul8 : (BitVec.ofNat 64 revP2.length <<< 3).toNat = 8 * revP2.length := by
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
            Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmul8] at hszLe
        have hsp3 := region_split_r (p := raw) (n1 := 8 * revP2.length)
          (n2 := capRaw - 8 * revP2.length) (n := capRaw) (by omega) (by omega)
          (by fperm hm3 :
            (region raw capRaw ⋆
             (LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty
               ((allocMapUnion cs2.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ Fr2)) m3)
        obtain ⟨mArr, mSp, hu3, hd3, hmReg, hmSp⟩ := sep_iff.mp hsp3
        obtain ⟨old, holdLen, hmArr⟩ := region_to_array64 revP2.length (by omega) hmReg
        have hinvSp : LkLiveHeapInv cfg.base.rt H2 mSp :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hmSp) hSt2.2.2.2.2.2.1
        obtain ⟨hdS, fnS, revPS, revES, hnaS, hhdS, hlenS, hargsS, hspEqS, _, hrmS⟩ :=
          sfModeV_liveExpr_appSpine_reach hinvSp (heapClosed_reach H2 _) heReach2 he2
        have hfnEqS :=
          sfModeV_lkMkAppSpine_inj fnS fnE revES revE hnaS hna (hspEqS.symm.trans hspEq)
        have hlenPS : revPS.length = revP2.length := by rw [hlenS, hfnEqS.2, ← hfnEq.2, hlen2]
        refine ⟨hdS, revPS, old, mSp, fun _ => True,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, hlenPS],
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; exact holdLen,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega,
          hrmS, trivial, sep_iff.mpr ⟨mArr, mSp, hu3, hd3, hmArr, rfl⟩, fun m4 hm4 => ?_⟩
        dsimp only [cont]; rw [ite_eq_right (liveExpr_ptr_props hhdS).1]
        let Fr' : SfAssemblyFrame :=
          ⟨⟨Fr.tcFr.allocs.insert raw capRaw,
            array64 raw revPS ⋆ region (raw + BitVec.ofNat 64 (8 * revPS.length))
              (capRaw - 8 * revPS.length) ⋆ Fr.tcFr.mem⟩, Fr.headPin⟩
        have hArrMem : ∀ mA, array64 raw revPS mA → raw ∈ mA := by
          cases hrv : revPS with
          | nil => rw [hrv] at hlenPS; simp at hlenPS; omega
          | cons x xs =>
            intro mA hmA; rw [array64_cons] at hmA
            exact sep_mem_of_left hmA fun _ => cell64_mem_base
        have hFr' : LkExtFramed Fr'.tcFr.allocs Fr'.tcFr.mem :=
          lkExtFramed_insert (fun _ h => sep_mem_of_left h hArrMem) hFr2
        obtain ⟨hdisj', hUnionEq⟩ :=
          sfModeV_allocMapUnion_insert_right (c := capRaw) hrawNone hdisj2
        have hm4Inv : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R f) Fr' Δ lps k m4 := by
          have h1 := sep_mono (fun _ hx => by subst hx; exact hmSp)
            (by fperm hm4 : (Eq mSp ⋆ array64 raw revPS) m4)
          refine ⟨⟨hFr', dyn2, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, hdisj', hSt2, hcs2, hfl2,
            hcompat2, hndV2, hch2, hlp2, hrlp2, hng2, ?_⟩,
            sfModeV_headPin_of_headEq hp2 hM2 (by dsimp only [Fr2] at h1
                                                  unfold lkTypeCheckerMem lkLocalCtxMem at h1
                                                  exact ⟨_, by fperm h1⟩)⟩
          dsimp only [Fr'] at *; rw [hUnionEq]; dsimp only [Fr2] at h1; rw [hlenPS]; fperm h1
        dsimp only [lkCps, lkApplyRevArgsLiveSpec]
        refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, ← hlenPS]
        refine mv_applyRevArgs_spec (Fr' := Fr') (R := R) revPS revES hlenS
          (fun _ hF => ⟨region (raw + BitVec.ofNat 64 (8 * revPS.length))
              (capRaw - 8 * revPS.length) ⋆ Fr.tcFr.mem,
            by dsimp only [Fr'] at hF; fperm hF⟩)
          revPS.length (Nat.le_refl _) H2 f fE m4 _ hm4Inv hfLive hargsS
          fun out H3 m5 hle23 hm5 hout => ?_
        have finishFree : ∀ (retV : BitVec 64) (H4 : LkHeapMap) (mF : Mem 64),
            LkHeapLeOn (sfRcReach cfg H0 R) H0 H4 →
            SfStrictTcInvHAt cfg Ψ fvSt H4
              (if retV = 0#64 then R else rcAdd1 R retV) Fr' Δ lps k mF →
            (retV ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H4 Δ retV r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
            lkCps lkTcU64VecFreeSpec (cfg.base.rt, raw, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m8 => Q (retV, ()) m8)) mF := by
          intro retV H4 mF hle04 hmF hRetSem
          dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_right hrawNe]
          rcases hmF with ⟨⟨_, dyn4, cs4, R_pin4, ngPfx4, ngIdx4, pfxNm4, hdisj4, hSt4, hcs4,
            hfl4, hcompat4, hndV4, hch4, hlp4, hrlp4, hng4, hmem4⟩, hp4⟩
          have hM4 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn4.head ⋆ R1) mF := by
            unfold lkTypeCheckerMem lkLocalCtxMem at hmem4; exact ⟨_, by fperm hmem4⟩
          have hcs4Raw : cs4.bufLive raw = none :=
            (hdisj4 raw).elim id fun hA' => by simp [Fr'] at hA'
          have hRawNoneA : Fr.tcFr.allocs raw = none := by
            unfold allocMapUnion at hrawNone
            cases hcb : cs2.bufLive raw with
            | none => rw [hcb] at hrawNone; exact hrawNone
            | some c => rw [hcb] at hrawNone; cases hrawNone
          have hU4None : allocMapUnion cs4.bufLive Fr.tcFr.allocs raw = none := by
            unfold allocMapUnion; rw [hcs4Raw]; exact hRawNoneA
          have hdisj4A : ∀ q, cs4.bufLive q = none ∨ Fr.tcFr.allocs q = none := fun q => by
            by_cases hqr : q = raw
            · subst hqr; exact Or.inl hcs4Raw
            · have hq4 := hdisj4 q; dsimp only [Fr'] at hq4; rwa [AllocMap.insert_ne _ hqr] at hq4
          have hU4Eq : allocMapUnion cs4.bufLive Fr'.tcFr.allocs =
              (allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw :=
            (sfModeV_allocMapUnion_insert_right (c := capRaw) hU4None hdisj4A).2
          have hErase4 : ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw).erase raw =
              allocMapUnion cs4.bufLive Fr.tcFr.allocs := by
            funext q; by_cases hq : q = raw
            · subst hq; simp [AllocMap.erase, hU4None]
            · simp [AllocMap.erase, AllocMap.insert, hq]
          let FrF : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.base.tc cfg.base.st dyn4.head dyn4.numIdx cfg.base.pool
              cfg.base.defSafety dyn4.er dyn4.lpP dyn4.recD dyn4.maxRecD dyn4.fl dyn4.err dyn4.pad
              dyn4.d1 dyn4.d2 dyn4.dn cfg.base.hooks cfg.base.natMax ⋆
            cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
            cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
            lkNameGenMem (cfg.base.st + 24#64) ngPfx4 ngIdx4 ⋆
            cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
            lkEnvLiveMemVerCov H4 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            SfUnifiedHooksMem cfg Ψ ⋆ (cs4.mem cfg.base.st ⋆ Fr.tcFr.mem)
          have hmFReg : (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
              ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              region raw capRaw ⋆ FrF) mF := by
            rw [hU4Eq] at hmem4
            have hA := sep_mono (fun _ ha => array64_to_region (by rw [hlenPS]; omega) ha)
              (by dsimp only [Fr', FrF] at hmem4 ⊢; fperm hmem4 : (array64 raw revPS ⋆
                (region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
                 (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
                    ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ FrF))) mF)
            have hMrg : ((region raw (8 * revPS.length) ⋆
                region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length)) ⋆
                (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
                  ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ FrF)) mF := by
              fperm hA
            rw [region_merge_eq (a := raw) (n1 := 8 * revPS.length)
              (n2 := capRaw - 8 * revPS.length) (n := capRaw)
              (by rw [hlenPS]; omega) (by omega)] at hMrg
            fperm hMrg
          refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
            (by rw [hErase4]
                exact lkExtFramed_sep_right
                  (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs4) hFr2))
            hmFReg fun m6 hm6 => ?_
          rw [hErase4] at hm6
          have hm6Inv : SfStrictTcInvHAt cfg Ψ fvSt H4
              (if retV = 0#64 then R else rcAdd1 R retV) Fr Δ lps k m6 :=
            ⟨⟨hFr2, dyn4, cs4, R_pin4, ngPfx4, ngIdx4, pfxNm4, hdisj4A, hSt4, hcs4, hfl4,
              hcompat4, hndV4, hch4, hlp4, hrlp4, hng4, by dsimp only [FrF] at hm6; fperm hm6⟩,
             sfModeV_headPin_of_headEq hp4 hM4 (by dsimp only [FrF] at hm6
                                                   unfold lkTypeCheckerMem lkLocalCtxMem at hm6
                                                   exact ⟨_, by fperm hm6⟩)⟩
          exact sfModeV_dec_scalar1_spec hm6Inv fun _ m7 hm7 => hQ retV H4 m7 hle04 hm7 hRetSem
        dsimp only; by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0]; rw [ite_eq_left ho0] at hm5
          refine sfStrict_setErr_ext_spec hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun H4 m5' he34 hm5' =>
              finishFree 0#64 H4 m5'
                (lift02 (hle23.trans (he34.1.to_on.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
                  (let h := liveFootprint_reach hSt2.2.1 (R := rcSupp (rcFull cfg.R_env R))
                    fun q hq =>
                      hSt2.2.2.2.2.2.2.2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
                                               unfold rcAdd1; omega)
                   ⟨h.2, h.1⟩)
                  hle23 fun _ h => TwoZoneReach.root h))))
                (by rw [ite_eq_left rfl]; exact hm5') fun h => absurd rfl h
        · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hm5
          refine finishFree out H3 m5 (lift02 hle23) (by rw [ite_eq_right ho0]; exact hm5)
            fun _ => ?_
          have houtL : LiveExprIn H3 out (lkMkAppSpine fE revE.reverse) := by
            have h1 := hout ho0
            rw [List.take_of_length_le (by rw [hlenS]; exact Nat.le_refl _), hfnEqS.2] at h1
            exact h1
          obtain ⟨r', hlcSp, hcohSp, hrTr, hdef⟩ := lkUnfoldAppSpine_isDefEqCastB hMeta
            (fun fn0' B htrF hFT =>
              let ⟨fn1', hcoh1, htr1, hdef1⟩ := hfSem fn0' B htrF hFT
              ⟨fn1', hlcF, hcoh1, htr1, hdef1⟩)
            revE hargsOk (by rw [← hspEq]; exact htr) heT
          exact ⟨r', ⟨lkMkAppSpine fE revE.reverse, houtL, hlcSp, hcohSp, hrTr⟩, hdef⟩

public section

/-! ## 2. Self-Closed Mode-V `lk_sf_tc_unfold_definition` (`SfStrictTcInvHAt` & `SfStrictTcInvH`) -/

/-- **Self-Closed Mode-V Unfold-Definition in `sfFullCompiledTcEnv Ψ`
(`SfStrictTcInvHAt → SfStrictTcInvHAt`!):** real compiled `lk_sf_tc_unfold_definition` for BOTH
Plain (`cfg.base.hooks = 0#64`) AND Live Mode-V (`cfg.base.hooks ≠ 0#64`) callbacks satisfying
`SfStrictModeVAccelSound cfg Ψ`, returning **FULL `SfStrictTcInvHAt`** (`lkNameGenMem (st+24)` +
`Fr.headPin` intact, ZERO downgrade to `SfUnifiedTcInvAt`, `0` mocks, `0` `Env.override`)! -/
theorem sfStrict_unfoldDef_modeV_selfClosed_full_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e e' Aty m}
    {Q : Post t1} (hv : okV lps) (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (heReach : sfRcReach cfg H R e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let eE := hd.choose
  obtain ⟨he, hlcE, hcohE, htr⟩ := hd.choose_spec
  change LiveExprIn H e eE at he
  change UnivTcFullCicBase.lkExprLC eE at hlcE
  change TrExprCohSub InBound bud env oc lkenv lps v Δ eE at hcohE
  change TrExprS env lkenv lps Δ eE e' at htr
  have hnd0 : LkHeapNoDanglingH H := hm.to_invH.to_noDangling
  have hRlive0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H p := by
    rcases hm with ⟨⟨_, _, _, _, _, _, _, _, hSt, _⟩, _⟩
    exact fun p hp => hSt.2.2.2.2.2.2.2 p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)
  have hfpRc0 : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) :=
    let h := liveFootprint_reach hnd0 hRlive0; ⟨h.2, h.1⟩
  have hAfterSf : ∀ (H1 : LkHeapMap) (m1 : Mem 64), LkHeapLeOn (sfRcReach cfg H R) H H1 →
      SfStrictTcInvHAt cfg Ψ fvSt H1 R Fr Δ lps k m1 →
      lkCps lkObjTagSpec (e, ()) (fun (t, ()) m2 =>
        if t = 5#32 then
          lkCps (lkSfTcUnfoldAppSpineSpec SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
            (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)) (cfg.base.tc, e, ()) Q m2
        else lkCps SfUnifiedUnfoldCoreSpec (cfg.base.tc, e, ()) Q m2) m1 := by
    intro H1 m1 hle01 hm1
    have hinv1 := hm1.to_liveHeapInv
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heReach he
    have heReach1 : sfRcReach cfg H1 R e :=
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle01
        (fun _ hp => TwoZoneReach.root hp) e heReach
    have lift01 : ∀ {H2}, LkHeapLeOn (sfRcReach cfg H1 R) H1 H2 →
        LkHeapLeOn (sfRcReach cfg H R) H H2 := fun hle12 =>
      hle01.trans (hle12.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle01
        fun _ hp => TwoZoneReach.root hp))
    refine liveExpr_objTag_ctor hinv1 he1 fun t _ _ _ _ _ => ?_; dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      obtain ⟨hd1, fnE, revP1, revE, hna1, hhd1, _, _, hspEq, hspMem1, _⟩ :=
        liveExpr_appSpine hinv1 he1
      have hspB := hSpineSmall fnE revE.reverse hspEq
      have hrevSmall : revE.length < 2 ^ 64 := by simpa [List.length_reverse] using hspB.1
      have hargsOk := (sfModeV_denVOfHC_appSpine_parts revE (hspEq ▸ hlcE) (hspEq ▸ hcohE)).2.2
      have ⟨R1p, hR1p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ R0) m1 := by
        rcases hm1 with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩, _⟩
        exact ⟨_, by unfold lkTypeCheckerMem at hmem1; fperm hmem1⟩
      refine ⟨cfg.base.st, cfg.base.rt, R1p, hR1p, hd1, _, hspMem1, ?_⟩; dsimp only [lkCps]
      refine sfModeV_unfoldCore_spec hMeta hm1 hhd1 ⟨hSmall, hspB.2⟩ hBvr hPoly
        fun f H2 m2 hle12 hm2 hf => ?_
      dsimp only; by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm2
        exact hQ 0#64 H2 m2 (lift01 hle12) (by rw [ite_eq_left rfl]; exact hm2)
          fun h => absurd rfl h
      · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm2
        obtain ⟨fE, hfLive, hlcF, hfSem⟩ := hf hf0
        have he2 : LiveExprIn H2 e eE :=
          liveExprIn_mono_on hle12 (heapClosed_reach H1 _) heReach1 he1
        have heReach2 : sfRcReach cfg H2 R e :=
          UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 (lift01 hle12)
            (fun _ hp => TwoZoneReach.root hp) e heReach
        exact mv_unfoldAppSpine_afterCore_spec hMeta hnd0 hRlive0 hm2 (lift01 hle12) he2 heReach2
          hfLive hlcF hna1 hspEq hrevSmall hargsOk htr heT hfSem hQ
    · rw [ite_eq_right ht5]
      have hsp0 := hSpineSmall eE [] (by rfl)
      exact sfModeV_unfoldCore_spec hMeta hm1 he1 ⟨hSmall, hsp0.2⟩ hBvr hPoly
        fun res H2 m2 hle12 hm2 hres => hQ res H2 m2 (lift01 hle12) hm2 fun hr0 => by
          obtain ⟨rE, hrL, hlcR, hdef⟩ := hres hr0
          obtain ⟨r', hcohR, hrTr, hEq⟩ := hdef e' Aty htr heT
          exact ⟨r', ⟨rE, hrL, hlcR, hcohR, hrTr⟩, hEq⟩
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hSfUnfoldRc
  have ⟨R0p, hR0p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ R0) m := by
    rcases hm with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩, _⟩
    exact ⟨_, by unfold lkTypeCheckerMem at hmem0; fperm hmem0⟩
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.hooks, R0p, hR0p, ?_⟩
  by_cases hh0 : cfg.base.hooks = 0#64
  · rw [ite_eq_left hh0]; exact hAfterSf H m (LkHeapLeOn.refl _ H) hm
  · rw [ite_eq_right hh0]
    refine sfStrict_accel_modeV_selfClosed_spec hv hModeV hm hd heT fun ar H1 m1 hle1 hm1 har => ?_
    have ⟨err1, Re1, hRe1⟩ : ∃ err Re, (cell (t := i32) (cfg.base.tc + 72#64) err ⋆ Re) m1 := by
      rcases hm1 with ⟨⟨_, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩, _⟩
      exact ⟨dyn1.err, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmem1; fperm hmem1⟩
    refine ⟨err1, Re1, hRe1, ?_⟩
    by_cases herr : err1 ≠ 0#32
    · rw [ite_eq_left herr]
      by_cases ha0 : ar ≠ 0#64
      · rw [ite_eq_left ha0]; rw [ite_eq_right ha0] at hm1
        refine sfStrict_dec_core_spec hm1 fun _ H2 m2 hle12 hm2 => ?_
        have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
          hle1.trans (hle12.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle1
            fun _ hp => TwoZoneReach.root hp))
        exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
      · rw [ite_eq_right ha0]
        have haEq : ar = 0#64 := Decidable.of_not_not ha0
        rw [ite_eq_left haEq] at hm1
        exact hQ 0#64 H1 m1 hle1 (by rw [ite_eq_left rfl]; exact hm1) fun h => absurd rfl h
    · rw [ite_eq_right herr]
      by_cases ha0 : ar ≠ 0#64
      · rw [ite_eq_left ha0]; exact hQ ar H1 m1 hle1 hm1 har
      · rw [ite_eq_right ha0]
        have haEq : ar = 0#64 := Decidable.of_not_not ha0
        rw [ite_eq_left haEq] at hm1
        exact hAfterSf H1 m1 hle1 hm1

/-- **Self-Closed Mode-V Unfold-Definition directly in `725`-Fn `sfMasterTcCbClosedEnv ro Ψ`
(`SfStrictTcInvHAt → SfStrictTcInvHAt`!):** real compiled `lk_sf_tc_unfold_definition` when
`cfg.base.hooks ≠ 0#64` (and Plain `hooks = 0#64`), returning FULL `SfStrictTcInvHAt`
(`lkNameGenMem (st+24)` + `Fr.headPin` intact, ZERO downgrade to `SfUnifiedTcInvAt`, `0` mocks,
`0` `Env.override`)! -/
theorem sfStrict_unfoldDef_modeV_selfClosed_sound {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hv : okV lps) (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (heReach : sfRcReach cfg H R e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    sfMasterTcCbClosedEnv ro Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv _ _ _ _ _ _ _
    (sfStrict_unfoldDef_modeV_selfClosed_full_sound hv hMeta hModeV hm heReach hd heT hSmall
      hSpineSmall hBvr hPoly hQ)

/-- **Caller-Owned `SfStrictTcOwned [e] → SfStrictTcInvH` Self-Closed Mode-V Unfold-Definition
directly in `725`-Fn `sfMasterTcCbClosedEnv ro Ψ`:** ZERO `sfRcReach` hypothesis needed! -/
theorem sfStrict_unfoldDef_modeV_selfClosed_owned_sound {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {H Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hv : okV lps) (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcOwned cfg Ψ H Fr Δ lps k [e] m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    sfMasterTcCbClosedEnv ro Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm
  have heReach : sfRcReach cfg H (rcAddList R [e]) e :=
    TwoZoneReach.root (by unfold rcSupp rcFull rcAddList rcAdd1; rw [ite_eq_left rfl]; omega)
  exact sfStrict_unfoldDef_modeV_selfClosed_sound hΨM hv hMeta hModeV hat heReach hd heT hSmall
    hSpineSmall hBvr hPoly fun nxt H' m' _ hat' hres => hQ nxt H' m' hat'.to_invH hres

/-- **Existential-`R` `SfStrictTcInvH` Self-Closed Mode-V Unfold-Definition directly in `725`-Fn
`sfMasterTcCbClosedEnv ro Ψ`** (when `e` is reachable from the ambient `R` or `cfg.R_env`)! -/
theorem sfStrict_unfoldDef_modeV_selfClosed_invH_sound {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {H Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hv : okV lps) (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : ∃ fvSt R, SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m ∧ sfRcReach cfg H R e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    sfMasterTcCbClosedEnv ro Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat, heReach⟩ := hm
  exact sfStrict_unfoldDef_modeV_selfClosed_sound hΨM hv hMeta hModeV hat heReach hd heT hSmall
    hSpineSmall hBvr hPoly fun nxt H' m' _ hat' hres => hQ nxt H' m' hat'.to_invH hres

/-! ## 3. Zero-Downgrade Master `725`-Fn Mode-V Certificate (`SfStrictModeVAllClosedBundle`) -/

/-- **Complete Zero-Downgrade `725`-Fn Strict Bridge + Live Mode-V Certificate
(`SfStrictModeVAllClosedBundle`):** upgrades `SF-E5`'s `SfStrictAll47Discharged` by closing the
LAST two Mode-V (`cfg.base.hooks ≠ 0#64`) downgrades (`lk_tc_accel_dispatch` AND
`lk_sf_tc_unfold_definition`) with FULL `SfStrictTcInvHAt` / `SfStrictTcInvH` self-closure
directly inside closed `725`-fn `sfMasterTcCbClosedEnv ro Ψ` (`0` mocks, `0` `Env.override`,
`0` `SfUnifiedTcInvAt` downgrades)! -/
structure SfStrictModeVAllClosedBundle {InBound bud env oc lkenv v okV}
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (Ψ : CodeSpecEnv) : Prop where
  all47 : SfStrictAll47Discharged cfg Ψ
  lift_master : EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ)
  accel_modeV_at : ∀ fvSt H R Fr Δ lps k e e' Aty m (Q : Post t1),
    okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') →
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  accel_modeV_invH : ∀ H Fr Δ lps k e e' Aty m (Q : Post t1),
    okV lps → SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ ar H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') →
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  unfoldDef_modeV_at : ∀ fvSt H R Fr Δ lps k e e' Aty m (Q : Post t1),
    okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m → sfRcReach cfg H R e →
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64) →
    (∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64)) →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded) →
    SfStrictPolyInstBridge cfg Ψ →
    (∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') →
    sfMasterTcCbClosedEnv ro Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  unfoldDef_modeV_owned : ∀ H Fr Δ lps k e e' Aty m (Q : Post t1),
    okV lps → SfStrictTcOwned cfg Ψ H Fr Δ lps k [e] m →
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64) →
    (∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64)) →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded) →
    SfStrictPolyInstBridge cfg Ψ →
    (∀ nxt H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') →
    sfMasterTcCbClosedEnv ro Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  master_sound : ∀ nm as bs xs m Q X,
    sfMasterTcCbClosedEnv ro Ψ nm as bs xs m Q X →
    ∃ f ∈ sfMasterTcCbMod.fns,
      f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X

/-- Direct assembly of the complete zero-downgrade `725`-fn certificate
`SfStrictModeVAllClosedBundle ro cfg Ψ` from `SfStrictModeVAccelSound cfg Ψ`! -/
theorem sfStrict_modeV_allClosed_masterCbClosed_certified {InBound bud env oc lkenv v okV}
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hModeV : SfStrictModeVAccelSound cfg Ψ) :
    SfStrictModeVAllClosedBundle ro cfg Ψ where
  all47 := sfStrict_all47_discharged_of_fullCompiled cfg Ψ hMeta
  lift_master := sfStrict_lift_masterCbClosed ro Ψ hΨM
  accel_modeV_at := fun _ _ _ _ _ _ _ _ _ _ _ _ hv hm hd heT hQ =>
    sfStrict_accel_modeV_selfClosed_sound hΨM hv hModeV hm hd heT hQ
  accel_modeV_invH := fun _ _ _ _ _ _ _ _ _ _ hv hm hd heT hQ =>
    sfStrict_accel_modeV_selfClosed_invH_sound hΨM hv hModeV hm hd heT hQ
  unfoldDef_modeV_at := fun _ _ _ _ _ _ _ _ _ _ _ _ hv hm heR hd heT hSm hSp hBv hPo hQ =>
    sfStrict_unfoldDef_modeV_selfClosed_sound hΨM hv hMeta hModeV hm heR hd heT hSm hSp hBv hPo hQ
  unfoldDef_modeV_owned := fun _ _ _ _ _ _ _ _ _ _ hv hm hd heT hSm hSp hBv hPo hQ =>
    sfStrict_unfoldDef_modeV_selfClosed_owned_sound hΨM hv hMeta hModeV hm hd heT hSm hSp hBv hPo hQ
  master_sound := sfMasterTcCbEnv_sound ro Ψ hΨM

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrict_unfoldDef_modeV_selfClosed_full_sound
#assert_std3 sfStrict_unfoldDef_modeV_selfClosed_sound
#assert_std3 sfStrict_unfoldDef_modeV_selfClosed_owned_sound
#assert_std3 sfStrict_unfoldDef_modeV_selfClosed_invH_sound
#assert_std3 SfStrictModeVAllClosedBundle
#assert_std3 sfStrict_modeV_allClosed_masterCbClosed_certified

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
