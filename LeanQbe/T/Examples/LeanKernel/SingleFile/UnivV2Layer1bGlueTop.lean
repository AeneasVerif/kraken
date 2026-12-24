/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 SingleFile Layer-1b `Γ1b` All-7 TC & All-4 Adapter Live Capstones (`UnivV2Layer1bGlueTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/
`abbrev .*Hyp`) direct `Γ1b` capstones eliminating `hΓ1b` completely:
- `lkSfV2Ad{Check,EnsureSort,IsProp,IsDefEq}_budgetApi_Γ1b_rawExt`: ALL `4` V2 TC adapters
  directly over `sfV2AdTcEnv ro Ψ semL2 Γ1b` with ZERO `hΓ1b` hypothesis!
- `sfMpzBoundLe_budgetApi_7entries_Γ1b_v2Plug_live`: ALL `7` MR 128 TC entries with LIVE hit/miss
  `lk_sf_v2_accel_cb` directly in `semL2 Γ1b` with ZERO `hΓ1b` hypothesis!
- `lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live`: ALL `4` V2 TC adapters with LIVE hit/miss
  `lk_sf_v2_accel_cb` directly in `sfV2AdTcEnv ro Ψ semL2 Γ1b` with ZERO `hΓ1b` hypothesis!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlueTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn liveFootprint_reach)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcWhnfDeepWpDecOom (lkDecExtUncondSpec)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach
open UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeTop
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugTop
open UnivV2Layer1bGlue
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Layer1bGlueTop leaked arch imports: {arch.toList}"


private theorem tb_readErr_write_destroyFree
    {M : Nat} {rt pool envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hmF0 : F mF0) (hAF0 : AllocFramedIn A mF0) (hFrA0 : LkExtFramed A (Eq mF0))
    (hmPack0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mPack)
    (hInv : SfTcMemSafeInvAtMemReachCleanEx
      (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H R A (Eq mPack) 0 128 m)
    (hK : ∀ errRaw H' m', MsStep R_env R H H' →
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H' R A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn errRaw))) m' →
      K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW := by
  let cfg := sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
    htc8 hrtNe henvNe hmGe hRecAr
  rcases hInv with ⟨H_sub, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hmFEq, hAF, hFrA, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
    hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, _hfl, _herr0,
    _hd1, _hd2, _hd3, hlen, hch, _hlp, hng, hngIdx, hm⟩, hHeq⟩
  cases hmFEq
  cases nodes with
  | cons _ _ => cases hlen
  | nil =>
    have hHead1 : dyn.head = 1#64 := match dyn.head, hch with | _, .nil => rfl
    refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
    have hmUnp : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
        (LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆
         sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0)) m := by
      have h0 := sep_mono (P := Eq mPack) (fun _ hx => hx ▸ hmPack0) (by fperm hm : (Eq mPack ⋆
        _) m)
      fperm h0
    refine sfV2AdBridge_writeOptU32_step (err := errFn dyn.err) hmUnp fun mW hmW => ?_
    obtain ⟨mPackW, mWRest, huPW, hdPW, hmPackW, hmWRest⟩ := sep_iff.mp
      (by fperm hmW : ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) ⋆ _) mW)
    have hFrAW : LkExtFramed A (Eq mPackW) := fun q c hqc m0 hm0 => by
      subst hm0
      obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp (by fperm hmPackW : (Eq mF0 ⋆ _) mPackW)
      rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hA ▸ hFrA0 q c hqc mF0 rfl))
    dsimp only [lkCps, lkSfFreeTcSpec]
    rw [ite_eq_right htc0]
    let A_base := allocMapUnion (rawBase.insert tcRaw tcCap) (allocMapUnion A_ext cs.bufLive)
    let A_tot := allocMapUnion A_base A
    let R_base : BitVec 64 → Nat := fun p =>
      ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
      rcFull R_env R p
    have hru : ∀ x p, rcUnitOpt x p = if x ≠ 0#64 ∧ p = x then 1 else 0 := fun x p => by
      unfold rcUnitOpt rcUnit; by_cases hx : x = 0#64 <;> by_cases hp : p = x <;> simp [hx, hp]
    have hRtotEq : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull R_env R p) =
        fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0) := by
      funext p; dsimp only [R_base, msLocRc, diagRc]
      rw [hHead1, hru dyn.d1, hru dyn.d2, hru dyn.dn]; omega
    have hAlg0 : LkAlgHeapInvLe M H_real
        (fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) :=
      hRtotEq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    let dynClr : SfTcDyn := { dyn with err := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hFrClr : LkExtFramed A_tot
        (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mPackW) :=
      msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dynClr)
        (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFrAW
    have hDecOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
        (K0 : Mem 64 → Prop),
        LkAlgHeapInvLe M H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty A_tot ⋆
          (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq mPackW)) m0 →
        (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 →
          (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
          LkAlgHeapInvLe M H1 Rx →
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty A_tot ⋆
            (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆
             Eq mPackW)) m1 → K0 m1) →
        (if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
      intro x H0 Rx m0 K0 hSt0 hm0 hk0
      by_cases hx : x ≠ 0#64
      · rw [ite_eq_left hx]
        have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
          funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx, hp]
        exact lkAlgLe_dec hFrClr (hEqR ▸ hSt0) hm0 fun _ H1 m1 hle hsub hSt1 hm1 =>
          hk0 H1 m1 hle hsub hSt1 hm1
      · rw [ite_eq_right hx]
        have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
          funext p; simp [hx]
        exact hk0 H0 m0 (LkHeapLeOn.refl _ H0) (fun _ o h => ⟨o, h, rfl⟩) (hEqR ▸ hSt0) hm0
    have hmWPack : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mPackW)) mW := by
      have h0 := sep_iff.mpr ⟨mPackW, mWRest, huPW, hdPW, rfl, hmWRest⟩; fperm h0
    refine ⟨stRaw, rt, _, by unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack, ?_⟩
    dsimp only [lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
    refine ⟨stRaw, rt, dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack, fun m1 hm1 => ?_⟩
    have hm1Fixed : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot ⋆
        (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆
         Eq mPackW)) m1 := by
      unfold msTcFixedMem lkTypeCheckerMem; dsimp only [cfg, dynClr]; fperm hm1
    have hAlg0' : LkAlgHeapInvLe M H_real (fun p =>
        (R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
        (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) := by
      have hEq : (fun p => (R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
          (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) =
        (fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) := by funext p; omega
      rwa [hEq]
    refine hDecOpt dyn.d1 H_real
      (fun p => R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
        (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) m1 _ hAlg0' hm1Fixed
      fun H1 m2 hle1 hsub1 hAlg1 hm2 => ?_
    have hAlg1' : LkAlgHeapInvLe M H1 (fun p =>
        (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
        (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) := by
      have hEq : (fun p => (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) =
        (fun p => R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) := by funext p; omega
      rwa [hEq]
    refine hDecOpt dyn.d2 H1
      (fun p => R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) m2 _ hAlg1' hm2
      fun H2 m3 hle2 hsub2 hAlg2 hm3 => ?_
    refine hDecOpt dyn.dn H2 R_base m3 _ hAlg2 hm3 fun H3 m4 hle3 hsub3 hAlg3 hm4 => ?_
    have hle1' : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H1 := fun p o hp ho =>
      hle1 p o (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; omega) p hp) ho
    have hle2' : LkHeapLeOn (HeapReach H1 (rcSupp R_base)) H1 H2 := fun p o hp ho =>
      hle2 p o (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; omega) p hp) ho
    have hLiveB0 : ∀ q, rcSupp R_base q → LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by
        have hEq : (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull R_env R q =
            R_base q + (if dyn.d1 ≠ 0#64 ∧ q = dyn.d1 then 1 else 0) +
              (if dyn.d2 ≠ 0#64 ∧ q = dyn.d2 then 1 else 0) +
              (if dyn.dn ≠ 0#64 ∧ q = dyn.dn then 1 else 0) := congrFun hRtotEq q
        dsimp only [rcSupp, cfg, sfV2AdMkCfg] at hq ⊢; rw [hEq]; omega)
    have hLiveB1 : ∀ q, rcSupp R_base q → LkLiveObjAtH H1 q := fun q hq =>
      hAlg1.2.2.2.2.2.2.2 q (by dsimp only [rcSupp] at hq ⊢; omega)
    have hle13 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H3 := by
      intro p o hp ho
      have ⟨o1, h1, hp1, ht1, hot1, hcs1⟩ := hle1' p o hp ho
      have hp1R : HeapReach H1 (rcSupp R_base) p :=
        heapReach_of_heapLeOn (liveFootprint_reach hnd hLiveB0) hle1'
          (fun _ h => TwoZoneReach.root h) p hp
      have ⟨o2, h2, hp2, ht2, hot2, hcs2⟩ := hle2' p o1 hp1R h1
      have hp2R : HeapReach H2 (rcSupp R_base) p :=
        heapReach_of_heapLeOn (liveFootprint_reach hAlg1.2.1 hLiveB1) hle2'
          (fun _ h => TwoZoneReach.root h) p hp1R
      have ⟨o3, h3, hp3, ht3, hot3, hcs3⟩ := hle3 p o2 hp2R h2
      exact ⟨o3, h3, hp3.trans (hp2.trans hp1), ht3.trans (ht2.trans ht1),
        hot3.trans (hot2.trans hot1), hcs3.trans (hcs2.trans hcs1)⟩
    have hsub13 : ∀ p o', H3 p = some o' → ∃ o0, H_real p = some o0 ∧ o'.pay = o0.pay :=
      fun p o3 h3 =>
        let ⟨o2, h2, e23⟩ := hsub3 p o3 h3
        let ⟨o1, h1, e12⟩ := hsub2 p o2 h2
        let ⟨o0, h0, e01⟩ := hsub1 p o1 h1
        ⟨o0, h0, e23.trans (e12.trans e01)⟩
    refine ⟨stRaw, rt, _, by unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4, ?_⟩
    dsimp only [lkCps, lkLctxDestroySpec]
    refine ⟨dyn.head, dyn.numIdx, pool, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
    refine Or.inr ?_
    dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by rw [hHead1]; decide))]
    refine ⟨dyn.lpP, hooks, _, by fperm hm5, fun m6 hm6 => ?_⟩
    have hm6Unp : (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
        region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) m6 := by
      have h0 := sep_mono (P := Eq mPackW) (fun _ hx => hx ▸ hmPackW)
        (by fperm hm6 : (Eq mPackW ⋆ _) m6)
      have h1 : (lkTypeCheckerMem tcRaw stRaw 1#64 0#64 pool safety dyn.er 0#64 dyn.recD
            dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64 ⋆
            (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
             lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mF0 ⋆
             (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)))) m6 := by
        unfold lkTypeCheckerMem; fperm h0
      have h2 := sep_mono (P := lkTypeCheckerMem tcRaw stRaw 1#64 0#64 pool safety dyn.er 0#64
          dyn.recD dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64)
        (P' := region tcRaw 120) (fun _ h => sfV2AdBridge_tcMem_to_region120 h) h1
      fperm h2
    have hspMrg : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
         sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
         lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv ⋆ Eq mExt ⋆ Eq mF0 ⋆
         (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)))) m6 := by
      fperm hm6Unp
    rw [region_merge_eq (a := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
      (by omega) (by omega)] at hspMrg
    have hTcDisjE : A_ext tcRaw = none := (hdisjRE tcRaw).resolve_left (by simp [AllocMap.insert])
    have hTcDisjC : cs.bufLive tcRaw = none := (hdisjRC tcRaw).resolve_left
      (by simp [AllocMap.insert])
    have hAtotTc : A_tot tcRaw = some tcCap := by
      dsimp only [A_tot, A_base, allocMapUnion]; simp [AllocMap.insert]
    let A_base0 := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hEraseEq : A_tot.erase tcRaw = allocMapUnion A_base0 A := by
      funext q; by_cases hqt : q = tcRaw
      · subst hqt; simp [AllocMap.erase, A_base0, allocMapUnion, hrawTc, hTcDisjE, hTcDisjC, hATc]
      · simp [AllocMap.erase, A_tot, A_base, A_base0, allocMapUnion, AllocMap.insert, hqt]
    have hEnv3 : lkEnvLiveMemVerCov H3 R_env envP envVer lkenv mEnv :=
      lkEnvLiveMemVerCov_mono_on hnd
        (fun q hq => hLiveB0 q (by dsimp only [rcSupp, R_base, rcFull] at hq ⊢; omega))
        (fun p o hp ho => hle13 p o
          (heapReach_mono_root (fun q hq => by
            dsimp only [rcSupp, R_base, rcFull] at hq ⊢; omega) p hp) ho) hmEnv.1
    have hExt3 : extInv H3 R_ext A_ext mExt :=
      extMono (fun p o hp ho => hle13 p o
        (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_base] at hq ⊢; omega) p hp) ho) hmExt
    have hcsWf3 : SfMemSafeCachesWf H3 R_pin cs :=
      sfMemSafeCachesWf_mono_on hnd
        (fun q hq => hLiveB0 q (by dsimp only [rcSupp, R_base] at hq ⊢; omega))
        (fun p o hp ho => hle13 p o
          (heapReach_mono_root (fun q hq => by
            dsimp only [rcSupp, R_base] at hq ⊢; omega) p hp) ho) hcsWf
    have hng3 : LiveNameIn H3 ngPfx pfxNm := by
      have hngRoot : HeapReach H_real (rcSupp (rcUnit ngPfx)) ngPfx :=
        TwoZoneReach.root (by simp [rcSupp, rcUnit])
      exact liveNameIn_mono_on (fun p o hp ho => hle13 p o
        (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_base, rcUnit] at hq ⊢; omega) p hp) ho)
        (heapClosed_reach _ _) hngRoot hng
    have hRawEnv : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv := fun q c hq =>
      (hRawOrig q c hq).imp id fun hE => hE H_real mEnv hmEnv.1
    have hFrFree := sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := pool) (envP :=
      envP)
      (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx)
      (R_rest := sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)))
      hRawEnv (extFramed hExt3) hcsWf3 hFrA0
    refine lkTwoZoneExt_free_buf htc0 (by omega) hAtotTc (hEraseEq.symm ▸ hFrFree)
      (by fperm hspMrg) fun m7 hm7 => ?_
    rw [hEraseEq] at hm7
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R_base) := by
      refine ⟨hAlg3.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
      obtain ⟨o0, h0, heqP⟩ := hsub13 p o hp
      have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
      have hr0 : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
          rcFull R_env R q)) p := by
        have hBackAll : ∀ q, HeapReach H3 (rcSupp R_base) q → HeapReach H_real (rcSupp R_base) q :=
          by
          intro q hq
          induction hq with
          | root hrt => exact TwoZoneReach.root hrt
          | step _ hedge ih =>
            refine TwoZoneReach.step ih ?_
            rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩,
              hmem⟩ |
              ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
            · obtain ⟨ox0, hox0, heqPx⟩ := hsub13 _ ox hox
              have hoxLe := hle13 _ ox0 ih hox0
              obtain ⟨ox', hox', _, ht', hot', _⟩ := hoxLe
              rw [hox] at hox'; cases hox'
              exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox0, hox0, ht' ▸ ht, hot' ▸ hot,
                heqPx.symm.trans hpx⟩⟩, hmem⟩
            · cases hpe
            · obtain ⟨ox0, hox0, heqPx⟩ := hsub13 _ ox hox
              obtain ⟨ox', hox', _, ht', _, _⟩ := hle13 _ ox0 ih hox0
              rw [hox] at hox'; cases hox'
              exact Or.inr ⟨es, ⟨hx0, hns, Or.inl ⟨ox0, ac, hox0, ht' ▸ ht,
                heqPx.symm.trans hpx⟩⟩, hmem⟩
            · cases hpe
        have hBack : HeapReach H_real (rcSupp R_base) p := hBackAll p hr
        exact heapReach_mono_root (fun q hq => by
          have hEq : (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull R_env R q =
              R_base q + (if dyn.d1 ≠ 0#64 ∧ q = dyn.d1 then 1 else 0) +
                (if dyn.d2 ≠ 0#64 ∧ q = dyn.d2 then 1 else 0) +
                (if dyn.dn ≠ 0#64 ∧ q = dyn.dn then 1 else 0) := congrFun hRtotEq q
          dsimp only [rcSupp] at hq ⊢; rw [hEq]; omega) p hBack
      exact hB0.2 p o0 a s d ls c hr0 h0 (heqP.symm.trans hpay)
    let H3_sub := lkHeapReachPart H3 (rcSupp R_base)
    have hSub3 : LkHeapStrictSub H3_sub H3 (rcSupp R_base) := lkHeapReachPart_strictSub hB3
    have hms03 : MsStep R_env R H (lkHeapMaskTwoZone H3_sub) := by
      have hStepRaw : MsStep R_env R H_sub H3_sub := by
        intro p o hr hp
        have hSubR : ∀ q, rcSupp (rcFull R_env R) q → rcSupp R_base q := fun q hq => by
          dsimp only [rcSupp, R_base] at hq ⊢; omega
        have hrReal : HeapReach H_real (rcSupp R_base) p :=
          heapReach_mono_root hSubR p (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p hr)
        have hrReal3 : HeapReach H3 (rcSupp R_base) p :=
          heapReach_of_heapLeOn (liveFootprint_reach hnd hLiveB0) hle13
            (fun _ h => TwoZoneReach.root h) p hrReal
        obtain ⟨o', ho', hpay, ht, hot, hcs⟩ := hle13 p o hrReal (hSub.1 p o hp)
        refine ⟨o', ?_, hpay, ht, hot, hcs⟩
        unfold H3_sub lkHeapReachPart; rw [ite_eq_left hrReal3]; exact ho'
      rw [hHeq]; exact msStep_mask hStepRaw
    have hdisjRE0 : ∀ p, rawBase p = none ∨ A_ext p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inl hrawTc
      · simpa [AllocMap.insert, hp] using hdisjRE p
    have hdisjRC0 : ∀ p, rawBase p = none ∨ cs.bufLive p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inl hrawTc
      · simpa [AllocMap.insert, hp] using hdisjRC p
    have hdisjBA0 : ∀ p, A_base0 p = none ∨ A p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inr hATc
      · rcases hdisjBA p with h1 | h2
        · left; simpa [A_base0, allocMapUnion_none_iff, AllocMap.insert, hp] using h1
        · exact Or.inr h2
    obtain ⟨m7A, m7E, hu7, hd7, hm7A, hm7E⟩ := sep_iff.mp (by fperm hm7 :
      ((LkTwoZoneExtInv rt H3 LkPersistMap.empty (allocMapUnion A_base0 A) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF0) ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) m7)
    exact hK dyn.err (lkHeapMaskTwoZone H3_sub) m7 hms03
      (sep_iff.mpr ⟨m7A, m7E, hu7, hd7,
        ⟨hCtxNe, hStNe, hrtNe, henvNe, hmGe, hRecAr,
         mF0, mExt, mEnv, H3_sub, H3, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
         rfl, hmF0, hAF0, hFrA0, hExt3, hEnv3, hRawEnv, hSub3, hdisjRE0, hdisjRC0, hdisjEC,
         hdisjBA0, hAlg3.1, hAlg3.2.1, hAlg3.2.2.1, hAlg3.2.2.2.1, hAlg3.2.2.2.2.1,
         hAlg3.2.2.2.2.2.1, hAlg3.2.2.2.2.2.2.1, hAlg3.2.2.2.2.2.2.2, hcsWf3, hng3, hngIdx,
         hm7A⟩, hm7E⟩)


private theorem tb_ad_2step {M stepCost minFloor maxB : Nat}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB) :
    minFloor + 2 * stepCost ≤ maxB := by
  have h1 : 2 ≤ tcMemSafeDagConst M * 129 := by unfold tcMemSafeDagConst; omega
  have := Nat.mul_le_mul_right stepCost h1; omega

private theorem tb_reachClean_live {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {d k : Nat} {m : Mem 64}
    (hInv : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := by
  rcases hInv with ⟨H_sub, ⟨_, _, _, H_real, dyn, cs, R_pin, R_ext, _, ngPfx, _, _, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩, rfl⟩
  intro q hq
  have hqTot : rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env R p) q := by dsimp only [rcSupp] at hq ⊢; omega
  rcases hLive q hqTot with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact lkLiveObjAtH_mask_iff.mpr
      (Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩))

private theorem tb_msStep_r {R_env R : BitVec 64 → Nat} {H H2 H3 : LkHeapMap} {r : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hLive : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H q)
    (h12 : MsStep R_env R H H2)
    (h23 : MsStep R_env (if r = 0#64 then R else rcAdd1 R r) H2 H3) : MsStep R_env R H H3 := by
  by_cases hr0 : r = 0#64
  · rw [ite_eq_left hr0] at h23; exact msStep_trans hnd hLive h12 h23
  · rw [ite_eq_right hr0] at h23; exact msStep_trans hnd hLive h12 (msStep_weaken_add1 h23)

private theorem tb_ad_bool_tail {M : Nat}
    {rt pool envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr r : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H H2 : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {mF0 mPack m2 : Mem 64} {Q : Post [i32]}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hmF0 : F mF0) (hAF0 : AllocFramedIn A mF0) (hFrA0 : LkExtFramed A (Eq mF0))
    (hmPack : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mPack)
    (hndH : LkHeapNoDanglingH H) (hLiveH : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H q)
    (hms12 : MsStep R_env R H H2)
    (hInv2 : SfTcMemSafeInvAtMemReachCleanEx
      (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H2 R A (Eq mPack) 0 128 m2)
    (hOut : ∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H' R A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') :
    if r = 2#32 then
      ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
        (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m2 ∧
        sfWriteOptU32 outErr
          (if lkSfTcErrToAdErr tcErr = 0#32 then 13#32 else lkSfTcErrToAdErr tcErr) m2 fun m3 =>
          lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
            (fun () m4 => Q (0#32, ()) m4) m3
    else
      sfWriteOptU32 outErr 0#32 m2 fun m3 =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () m4 => Q (if r = 1#32 then 1#32 else 0#32, ()) m4) m3 := by
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact tb_readErr_write_destroyFree (pool := pool) (extInv := extInv) extMono extFramed
      (errFn := fun e0 => if lkSfTcErrToAdErr e0 = 0#32 then 13#32 else lkSfTcErrToAdErr e0)
      hCtxNe hStNe htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig
      hmF0 hAF0 hFrA0 hmPack hInv2 fun errRaw H3 m3 hms23 hm3 =>
        hOut 0#32 (if lkSfTcErrToAdErr errRaw = 0#32 then 13#32 else lkSfTcErrToAdErr errRaw)
          H3 m3 (Or.inl rfl) (msStep_trans hndH hLiveH hms12 hms23) hm3
  · rw [ite_eq_right hr2]
    obtain ⟨_, _, _, hW⟩ := tb_readErr_write_destroyFree (pool := pool) (extInv := extInv)
      extMono extFramed (errFn := fun _ => 0#32)
      hCtxNe hStNe htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig
      hmF0 hAF0 hFrA0 hmPack hInv2 fun _ H3 m3 hms23 hm3 =>
        hOut (if r = 1#32 then 1#32 else 0#32) 0#32 H3 m3
          (by by_cases hr1 : r = 1#32 <;> simp [hr1])
          (msStep_trans hndH hLiveH hms12 hms23) hm3
    exact hW

public section

/-- **V2 TC Adapter 1/4 Direct MR 128 Discharge (`lkSfV2AdCheck_budgetApi_Γ1b_rawExt`):**
total memory safety (`XPost := False`, `0` leaks, `MsStep`) of `lk_sf_v2_ad_check` directly over
`sfV2AdTcEnv ro Ψ semL2 Γ1b` (`0` `hΓ1b`!) via MR 128's `sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt`
at clamped `fl = 128` with **ZERO temporary TC hypotheses** and **ZERO open structures**! -/
theorem lkSfV2AdCheck_budgetApi_Γ1b_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {M : Nat} {rt pool envP envVer stRaw ctxRaw hooks mrd fuel e lps outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hAcc : ∀ tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv)
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {eE : LkExpr} {lpV : List LkName} {m : Mem 64} {Q : Post [i64]}
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lps lpV) (hRlp : HeapReach H (rcSupp R_env) lps)
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' →
      Q (r, ()) m') :
    sfV2AdTcEnv ro Ψ semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) "lk_sf_v2_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envP, safety, e, lps, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (tb_ad_2step hB)
  let S_ck : Spec [i64, i64, i64] [i64] := fun (tc, e0, lp0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
      (henvNe : envP ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr
      SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
        (Eq mPack) 0 128 m0 ∧
      LiveExprIn H e0 eE ∧ RcReachMs R_env R H e0 ∧
      LiveLpsIn H lp0 lpV ∧ HeapReach H (rcSupp R_env) lp0 ∧
      ∀ r H' m', MsStep R_env R H H' →
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H'
          (if r = 0#64 then R else rcAdd1 R r) A (Eq mPack) 0 128 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q0 (r, ()) m'
  have hS_ck : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)).Has "lk_tc_check"
      S_ck := by
    rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv, he0, hre0, hlp0, hrlp0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
      (sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr)
      (rawBase.insert tc tcCap) extInv extMono extFramed hΨM hΨLe
      (hAcc tc tcCap htc8 hrtNe henvNe hmGe hRecAr) hB).1
      (Nat.le_refl 128) hInv he0 hre0 hlp0 hrlp0 hk0
  have hS_ckM : SpecMono S_ck := by
    rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
    exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3, h4, h5,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_check ro Ψ semL2
    (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
    (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ckM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ck
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine sfV2AdBridge_allocTc_to_reachCleanEx hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h)
          (by rw [ite_eq_left rfl]; fperm hm2))
    fun tcRaw tcCap mF0 mPack m1 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv1, he, hRe, hlp, hRlp,
    fun r H2 m2 hms12 hInv2 hrE2 => ?_⟩
  refine tb_readErr_write_destroyFree (pool := pool) (extInv := extInv) extMono extFramed
    (errFn := fun e0 => if r = 0#64 ∧
      lkSfTcErrToAdErr e0 = 0#32 then 13#32 else lkSfTcErrToAdErr e0)
    hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig
    hmF0 hAF0 hFrA0 hmPack hInv2
    fun errRaw H3 m3 hms23 hm3 =>
      hOut r (if r = 0#64 ∧ lkSfTcErrToAdErr errRaw = 0#32 then 13#32 else lkSfTcErrToAdErr errRaw)
        H3 m3 (tb_msStep_r (msReachClean_to_noDangling hInv1) (tb_reachClean_live hInv1) hms12
          hms23)
        (fun hr0 => let ⟨rE, hre⟩ := hrE2 hr0; ⟨rE, liveExprIn_mono_on hms23
          (heapClosed_reach _ _) (TwoZoneReach.root (by
            rw [ite_eq_right hr0]; dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)) hre⟩) hm3

/-- **V2 TC Adapter 2/4 Direct MR 128 Discharge (`lkSfV2AdEnsureSort_budgetApi_Γ1b_rawExt`):**
total memory safety (`XPost := False`, `0` leaks, `MsStep`) of `lk_sf_v2_ad_ensure_sort` directly
over `sfV2AdTcEnv ro Ψ semL2 Γ1b` (`0` `hΓ1b`!) via
`sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt` (`fl = 128`,
**ZERO temporary TC hypotheses**, **ZERO open structures**)! -/
theorem lkSfV2AdEnsureSort_budgetApi_Γ1b_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {M : Nat} {rt pool envP envVer stRaw ctxRaw hooks mrd fuel se oe outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hAcc : ∀ tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv)
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {seE : LkExpr} {m : Mem 64} {Q : Post [i64]}
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (hse : LiveExprIn H se seE) (hRse : RcReachMs R_env R H se)
    (hoeL : LkLiveObjAtH H oe) (hRoe : oe = 0#64 ∨ RcReachMs R_env R H oe)
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' →
      Q (r, ()) m') :
    sfV2AdTcEnv ro Ψ semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) "lk_sf_v2_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envP, safety, se, oe, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (tb_ad_2step hB)
  let S_es : Spec [i64, i64, i64] [i64] := fun (tc, e0, s0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
      (henvNe : envP ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr
      SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
        (Eq mPack) 0 128 m0 ∧
      LiveExprIn H e0 seE ∧ RcReachMs R_env R H e0 ∧
      LkLiveObjAtH H s0 ∧ (s0 = 0#64 ∨ RcReachMs R_env R H s0) ∧
      ∀ r H' m', MsStep R_env R H H' →
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H'
          (if r = 0#64 then R else rcAdd1 R r) A (Eq mPack) 0 128 m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q0 (r, ()) m'
  have hS_es : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)).Has "lk_tc_ensure_sort"
      S_es := by
    rintro ⟨tc, e0, s0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv, he0, hre0, hs0, hrs0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
      (sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr)
      (rawBase.insert tc tcCap) extInv extMono extFramed hΨM hΨLe
      (hAcc tc tcCap htc8 hrtNe henvNe hmGe hRecAr) hB).2.1
      (Nat.le_refl 128) hInv he0 hre0 hs0 hrs0 hk0
  have hS_esM : SpecMono S_es := by
    rintro ⟨tc, e0, s0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
    exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3, h4, h5,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_ensure_sort ro Ψ semL2
    (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
    (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_esM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_es
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine sfV2AdBridge_allocTc_to_reachCleanEx hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h)
          (by rw [ite_eq_left rfl]; fperm hm2))
    fun tcRaw tcCap mF0 mPack m1 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv1, hse, hRse, hoeL, hRoe,
    fun r H2 m2 hms12 hInv2 hrE2 => ?_⟩
  refine tb_readErr_write_destroyFree (pool := pool) (extInv := extInv) extMono extFramed
    (errFn := fun e0 => if r = 0#64 ∧ lkSfTcErrToAdErr e0 = 0#32 then 7#32 else lkSfTcErrToAdErr e0)
    hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig
    hmF0 hAF0 hFrA0 hmPack hInv2
    fun errRaw H3 m3 hms23 hm3 =>
      hOut r (if r = 0#64 ∧ lkSfTcErrToAdErr errRaw = 0#32 then 7#32 else lkSfTcErrToAdErr errRaw)
        H3 m3 (tb_msStep_r (msReachClean_to_noDangling hInv1) (tb_reachClean_live hInv1) hms12
          hms23)
        (fun hr0 => let ⟨uE, hre⟩ := hrE2 hr0; ⟨uE, liveExprIn_mono_on hms23
          (heapClosed_reach _ _) (TwoZoneReach.root (by
            rw [ite_eq_right hr0]; dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)) hre⟩) hm3

/-- **V2 TC Adapter 3/4 Direct MR 128 Discharge (`lkSfV2AdIsProp_budgetApi_Γ1b_rawExt`):**
total memory safety (`XPost := False`, `0` leaks, `MsStep`) of `lk_sf_v2_ad_is_prop` directly over
`sfV2AdTcEnv ro Ψ semL2 Γ1b` (`0` `hΓ1b`!) via
`sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt` (`fl = 128`,
**ZERO temporary TC hypotheses**, **ZERO open structures**)! -/
theorem lkSfV2AdIsProp_budgetApi_Γ1b_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {M : Nat} {rt pool envP envVer stRaw ctxRaw hooks mrd fuel ty outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hAcc : ∀ tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv)
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (hty : LiveExprIn H ty tyE) (hRty : RcReachMs R_env R H ty)
    (hOut : ∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H' R A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' →
      Q (ret, ()) m') :
    sfV2AdTcEnv ro Ψ semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) "lk_sf_v2_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] (ctxRaw, envP, safety, ty, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (tb_ad_2step hB)
  let S_ip : Spec [i64, i64] [i32] := fun (tc, e0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
      (henvNe : envP ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr
      SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
        (Eq mPack) 0 128 m0 ∧
      LiveExprIn H e0 tyE ∧ RcReachMs R_env R H e0 ∧
      ∀ res H' m', MsStep R_env R H H' →
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H' R A
          (Eq mPack) 0 128 m' → Q0 (res, ()) m'
  have hS_ip : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)).Has "lk_tc_is_prop"
      S_ip := by
    rintro ⟨tc, e0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv, he0, hre0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
      (sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr)
      (rawBase.insert tc tcCap) extInv extMono extFramed hΨM hΨLe
      (hAcc tc tcCap htc8 hrtNe henvNe hmGe hRecAr) hB).2.2.1
      (Nat.le_refl 128) hInv he0 hre0 fun res H' m' hms hInv' _ => hk0 res H' m' hms hInv'
  have hS_ipM : SpecMono S_ip := by
    rintro ⟨tc, e0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3, hk⟩ hi
    exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3,
      fun res H' m' a b => hi _ _ (hk res H' m' a b)⟩
  apply sfV2AdTcEnv_has_ad_is_prop ro Ψ semL2
    (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
    (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ipM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ip
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdIsPropSpec]
  refine sfV2AdBridge_allocTc_to_reachCleanEx hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#32 15#32 H m2 (Or.inl rfl) (msStep_refl R_env R H) (by fperm hm2))
    fun tcRaw tcCap mF0 mPack m1 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv1, hty, hRty,
    fun r H2 m2 hms12 hInv2 => tb_ad_bool_tail (pool := pool) (extInv := extInv) extMono extFramed
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig
      hmF0 hAF0 hFrA0 hmPack (msReachClean_to_noDangling hInv1) (tb_reachClean_live hInv1)
      hms12 hInv2 hOut⟩

/-- **V2 TC Adapter 4/4 Direct MR 128 Discharge (`lkSfV2AdIsDefEq_budgetApi_Γ1b_rawExt`):**
total memory safety (`XPost := False`, `0` leaks, `MsStep`) of `lk_sf_v2_ad_is_def_eq` directly
over `sfV2AdTcEnv ro Ψ semL2 Γ1b` (`0` `hΓ1b`!) via
`sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt` (`fl = 128`,
**ZERO temporary TC hypotheses**, **ZERO open structures**)! -/
theorem lkSfV2AdIsDefEq_budgetApi_Γ1b_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {M : Nat} {rt pool envP envVer stRaw ctxRaw hooks mrd fuel t s outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hAcc : ∀ tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv)
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hOut : ∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H' R A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' →
      Q (ret, ()) m') :
    sfV2AdTcEnv ro Ψ semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) "lk_sf_v2_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] (ctxRaw, envP, safety, t, s, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (tb_ad_2step hB)
  let S_de : Spec [i64, i64, i64] [i32] := fun (tc, t0, s0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
      (henvNe : envP ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr
      SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
        (Eq mPack) 0 128 m0 ∧
      LiveExprIn H t0 tE ∧ RcReachMs R_env R H t0 ∧
      LiveExprIn H s0 sE ∧ RcReachMs R_env R H s0 ∧
      ∀ res H' m', MsStep R_env R H H' →
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H' R A
          (Eq mPack) 0 128 m' → Q0 (res, ()) m'
  have hS_de : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)).Has "lk_tc_is_def_eq"
      S_de := by
    rintro ⟨tc, t0, s0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv, ht0, hrt0, hs0, hrs0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
      (sfV2AdMkCfg M rt pool envP envVer stRaw tc hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr)
      (rawBase.insert tc tcCap) extInv extMono extFramed hΨM hΨLe
      (hAcc tc tcCap htc8 hrtNe henvNe hmGe hRecAr) hB).2.2.2.1
      (Nat.le_refl 128) hInv ht0 hrt0 hs0 hrs0 hk0
  have hS_deM : SpecMono S_de := by
    rintro ⟨tc, t0, s0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
    exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, h1, h2, h3, h4, h5,
      fun res H' m' a b => hi _ _ (hk res H' m' a b)⟩
  apply sfV2AdTcEnv_has_ad_is_def_eq ro Ψ semL2
    (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
    (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_deM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_de
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdIsDefEqSpec]
  refine sfV2AdBridge_allocTc_to_reachCleanEx hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#32 15#32 H m2 (Or.inl rfl) (msStep_refl R_env R H) (by fperm hm2))
    fun tcRaw tcCap mF0 mPack m1 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hmGe, hRecAr, hInv1, ht, hRt, hs, hRs,
    fun r H2 m2 hms12 hInv2 => tb_ad_bool_tail (pool := pool) (extInv := extInv) extMono extFramed
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hmGe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig
      hmF0 hAF0 hFrA0 hmPack (msReachClean_to_noDangling hInv1) (tb_reachClean_live hInv1)
      hms12 hInv2 hOut⟩

/-- **MR 128 ALL-7 TC Entries Live V2 Accelerator Capstone
(`sfMpzBoundLe_budgetApi_7entries_Γ1b_v2Plug_live`):**
wires LIVE hit/miss `lk_sf_v2_accel_cb` (`hooks ≠ 0#64`, **ZERO `hCbMiss`**!) directly into ALL `7`
MR 128 TC entries via `sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt` (`0` `hΓ1b`!)! -/
theorem sfMpzBoundLe_budgetApi_7entries_Γ1b_v2Plug_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ Ψ1b : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    {fl : Nat}
    (hB128 : minFloor + tcMemSafeDagConst cfg.M * 129 * stepCost ≤ maxB)
    (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer
      cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm
      cw csH sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_tc_check" [i64, i64, i64] [i64] (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q (fun _ _ _ _ =>
        False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_tc_is_prop" [i64, i64] [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ =>
        False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_tc_whnf" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m') →
      semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_tc_infer" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q (fun _ _ _ _ =>
        False)) :=
  sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro cfg rawBase
    (SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer cfg.hooks
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH
      sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32)
    (fun hle h => sfV2AccelPlugExtInv_mono hle h)
    (fun h => sfV2AccelPlugExtInv_framed h)
    hΨM1 hΨLe
    (fun hHk0 => sfMemSafeAccelReachExtOk_v2Plug_live api ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΨNb
      hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
      hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase hB128 hHk0 hCb0 hCb
        hRoGnd hPmGnd hJitExec hEP hHP)
    hB

/-- **ALL-4 V2 TC Adapters Live Hit/Miss Capstone (`lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live`):**
wires LIVE hit/miss `lk_sf_v2_accel_cb` (`hooks ≠ 0#64`, **ZERO `hCbMiss`**!) directly into ALL `4`
V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`)! -/
theorem lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ Ψ1b : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {M : Nat} {rt pool envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
      actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH
      u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) := by
  let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
    actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
    pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
  have hAcc : ∀ {safety : BitVec 32} tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv :=
    fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
      sfMemSafeAccelReachExtOk_v2Plug_live api ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΨNb
        hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM
        hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks _ lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        (rawBase.insert tcRaw tcCap) hB hHk0 hCb0 hCb hRoGnd hPmGnd hJitExec
  exact ⟨fun hPre he hRe hlp hRlp hOut =>
      lkSfV2AdCheck_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre he hRe hlp hRlp hOut,
    fun hPre hse hRse hoe hRoe hOut =>
      lkSfV2AdEnsureSort_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hse hRse hoe hRoe hOut,
    fun hPre hty hRty hOut =>
      lkSfV2AdIsProp_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hty hRty hOut,
    fun hPre ht hRt hs hRs hOut =>
      lkSfV2AdIsDefEq_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre ht hRt hs hRs hOut⟩

end

#assert_std3 lkSfV2AdCheck_budgetApi_Γ1b_rawExt
#assert_std3 lkSfV2AdEnsureSort_budgetApi_Γ1b_rawExt
#assert_std3 lkSfV2AdIsProp_budgetApi_Γ1b_rawExt
#assert_std3 lkSfV2AdIsDefEq_budgetApi_Γ1b_rawExt
#assert_std3 sfMpzBoundLe_budgetApi_7entries_Γ1b_v2Plug_live
#assert_std3 lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlueTop
