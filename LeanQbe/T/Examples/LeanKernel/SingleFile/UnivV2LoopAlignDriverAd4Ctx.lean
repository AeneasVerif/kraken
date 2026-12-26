/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlueTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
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
# V2 Loop Invariant Alignment — Piece 2d: `ctxRaw`/`opsRaw`-Framed & Unmasked-`H_pin` V2 Adapters
(`SingleFile/UnivV2LoopAlignDriverAd4Ctx`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Generalizes `SfV2AdPreInv` + `lkSfV2Ad*_budgetApi_Γ1b_rawExt` to:
1. Frame `A` (specifically `ctxRaw` + `opsRaw` allocated by `c0_mheap_malloc` inside
   `lk_sf_v2_check_decl_hooks`) directly inside `mCtxOps` (the combined spatial chunk holding
   `sfCtxMem ctxRaw ... ⋆ Eq mF ⋆ cell (opsRaw + 48) errSlot`) — preserving `AllocFramedIn A` and
   `LkExtFramed A` across `sfWriteOptU32` on `opsRaw + 48`!
2. Pin `cfg.heapEnvPin := fun Hx => LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin Hx`
   so every adapter returns **UNMASKED** `LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H_real'`
   directly, with ZERO `hΓ₀`, ZERO `hΓ1b`, ZERO 25-`.Has`, ZERO `hJitExec`, and ZERO state bridges!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4Ctx

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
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
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn liveFootprint_reach
   LkRcInv LkHeapMpzWf)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach
open UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open UnivTcBudgetStepMemSafeBase
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeTop
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase
open UnivV2Layer1bGlue
open UnivV2LoopAlignDriverCbGate
open UnivV2LoopAlignDriverCbNb5
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverAd4Ctx leaked arch imports: {arch.toList}"

/-! ## 1. `ctxRaw`/`opsRaw`-Framed Pre-Invariant & Pinned-`H_pin` `SfTcMemSafeCfg` -/

public section

/-- Pinned-`H_pin` `SfTcMemSafeCfg` constructor carrying `heapEnvPin := LkHeapLeOn (HeapReach
H_pin (rcSupp R_env)) H_pin` so every MR 128 TC call preserves unmasked `H_pin ⊑ H_real'`! -/
@[expose] def v2DrvAdMkCfg (rt envP envVer stRaw tcRaw hooks : BitVec 64)
    (safety : BitVec 32) (lkenv : LkEnv) (R_env : BitVec 64 → Nat) (H_pin : LkHeapMap)
    (envPin : Mem 64 → Prop)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) : SfTcMemSafeCfg :=
  { rt := rt, st := stRaw, tc := tcRaw, pool := 0#64, envP := envP, envVer := envVer,
    lkenv := lkenv, R_env := R_env, hooks := hooks, defSafety := safety,
    natMax := 134217728#64, M := 0, tc8Ne := htc8, rtNe := hrtNe, envPNe := henvNe,
    natMaxLt := by unfold lkMaxMpzLimbs; decide, mGe := Or.inl rfl, recArityLt := hRecAr,
    envMemPin := envPin,
    heapEnvPin := fun Hx => LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin Hx,
    heapEnvPin_mono := fun hle h0 => UnivV2AccelTcPlugOps.plug_heapLeOn_trans h0 hle }

/-- **`ctxRaw`/`opsRaw`-Framed & Unmasked-`H_pin` Pre-`alloc_tc` V2 Adapter Invariant
(`v2DrvAdCtxPreInv`):**
frames `A` directly in `mCtxOps` (`sfCtxMem ctxRaw ... ⋆ Eq mF ⋆ optErr outErr oldErr`),
accounting for live `c0_mheap_malloc` allocations `ctxRaw` and `opsRaw` in `ext`, and pins
unmasked `LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H_real`! -/
@[expose] def v2DrvAdCtxPreInv (rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64)
    (le pad oldErr : BitVec 32) (lkenv : LkEnv) (R_env : BitVec 64 → Nat)
    (H_pin : LkHeapMap) (envPin : Mem 64 → Prop) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envP ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  ∃ (mCtxOps mF mExt mEnv : Mem 64) (H_sub H_real : LkHeapMap) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
    let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    H = lkHeapMaskTwoZone H_sub ∧
    LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H_real ∧
    (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps ∧
    F mF ∧ AllocFramedIn A mCtxOps ∧ LkExtFramed A (Eq mCtxOps) ∧
    extInv H_real R_ext A_ext mExt ∧
    lkEnvLiveMemVerCov H_real R_env envP envVer lkenv mEnv ∧
    envPin mEnv ∧
    (∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) ∧
    LkHeapStrictSub H_sub H_real (rcSupp R_tot) ∧
    (∀ p, rawBase p = none ∨ A_ext p = none) ∧
    (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_base p = none ∨ A p = none) ∧
    LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
    (∀ p e, LiveExprIn H_real p e → TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 0 ∧
      LkExprEmptyMData e) ∧
    LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
    (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
    LkRcInv H_real R_tot ∧
    (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
    SfMemSafeCachesWf H_real R_pin cs ∧
    LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    (LkTwoZoneExtInv rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
     Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps) m

end

/-! ## 2. Private Bridge Helpers (Same-Domain `outErr` Write, `alloc_tc` Entry,
  `destroy/free` Exit) -/

private theorem dc_cell64_base {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) : a ∈ m :=
  mem_dom_of_region_pos (by decide) (cell_to_region (b := 8) hc)

private theorem dc_cell64_det {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  let ⟨_, hm1⟩ := h1; let ⟨_, hm2⟩ := h2
  Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem dc_mkCfg_tc8Ne {tcRaw : BitVec 64} {tcCap : Nat}
    (h120 : 120 ≤ tcCap) (hfit : tcRaw.toNat + tcCap < 2 ^ 64) : tcRaw + 8#64 ≠ 0#64 := by
  intro h; have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h1
  simp at h1

private theorem dc_region_split {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  rw [← region_merge_eq hs hfit] at hm; fperm hm

private theorem dc_rawBase_to_cfg {rt envP envVer stRaw tcRaw hooks : BitVec 64}
    {safety : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat} {H_pin : LkHeapMap}
    {envPin : Mem 64 → Prop} {rawBase : AllocMap} {mEnv : Mem 64}
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRaw : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) :
    RawBaseFramedIn (v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
      htc8 hrtNe henvNe hRecAr) rawBase mEnv := by
  intro q c hq
  rcases hRaw q c hq with rfl | henv
  · left; intro dyn ngPfx ngIdx m0 hm0
    obtain ⟨mC, mRest, hU, _, hC, _⟩ := sep_iff.mp
      (by unfold msTcFixedMem at hm0; fperm hm0 : (cell64 q rt ⋆ _) m0)
    rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (dc_cell64_base hC))
  · exact Or.inr henv

private theorem dc_cell32_sameDom {p : BitVec 64} {v1 v2 : BitVec 32} {m1 m2 : Mem 64}
    (h1 : cell (t := i32) p v1 m1) (h2 : cell (t := i32) p v2 m2) (k : BitVec 64) :
    k ∈ m1 ↔ k ∈ m2 :=
  (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 4) h1) k).trans
    (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 4) h2) k).symm

private theorem dc_writeOptU32_sameDom {p : BitVec 64} {oldV newV : BitVec 32}
    {mBase m0 : Mem 64} {K : Mem 64 → Prop}
    (h0 : ((if p = 0#64 then emp else cell (t := i32) p oldV) ⋆ Eq mBase) m0)
    (hK : ∀ m1, (∀ k, k ∈ m1 ↔ k ∈ m0) →
      ((if p = 0#64 then emp else cell (t := i32) p newV) ⋆ Eq mBase) m1 → K m1) :
    sfWriteOptU32 p newV m0 K := by
  dsimp only [sfWriteOptU32]
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h0 ⊢; exact hK m0 (fun _ => Iff.rfl) (by rw [ite_eq_left hp]; exact h0)
  · rw [ite_eq_right hp] at h0 ⊢
    refine ⟨oldV, Eq mBase, h0, fun m1 hm1 => hK m1 (fun k =>
      ?_) (by rw [ite_eq_right hp]; exact hm1)⟩
    obtain ⟨mC0, mB0, hu0, _, hC0, hB0⟩ := sep_iff.mp h0
    obtain ⟨mC1, mB1, hu1, _, hC1, hB1⟩ := sep_iff.mp hm1
    subst hB0; subst hB1
    rw [← hu1, ← hu0, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, dc_cell32_sameDom hC1 hC0 k]

private theorem dc_allocFramed_sameDom {A : AllocMap} {m0 m1 : Mem 64}
    (hAF : AllocFramedIn A m0) (hFr : LkExtFramed A (Eq m0))
    (hsd : ∀ k, k ∈ m1 ↔ k ∈ m0) :
    AllocFramedIn A m1 ∧ LkExtFramed A (Eq m1) :=
  ⟨fun q c hq =>
     let ⟨h1, h2, h3, h4⟩ := hAF q c hq; ⟨h1, h2, fun i hi => (hsd _).mpr (h3 i hi), h4⟩,
   fun q c hq _ hmx => hmx ▸ (hsd q).mpr (hFr q c hq m0 rfl)⟩

private theorem dc_allocTc_to_reachCleanEx
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {H_pin : LkHeapMap} {envPin : Mem 64 → Prop} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hPre : v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env H_pin envPin rawBase extInv H R A F m)
    (hOom : ∀ m', v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env H_pin envPin rawBase extInv H R A F m' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (mCtxOps mF0 mPack m' : Mem 64)
      (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
        htc8 hrtNe henvNe hRecAr
      tcRaw ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      rawBase tcRaw = none → A tcRaw = none →
      (∀ q c, rawBase q = some c → q ≠ stRaw →
        ∃ dyn ngP ngI m0, msTcFixedMem cfg dyn ngP ngI m0 ∧ q ∉ m0) →
      F mF0 →
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps →
      AllocFramedIn A mCtxOps → LkExtFramed A (Eq mCtxOps) →
      (Eq mCtxOps ⋆ region (tcRaw + 120#64) (tcCap - 120)) mPack →
      SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tcRaw tcCap) extInv H R A
        (Eq mPack) 0 128 m' →
      Q (tcRaw, ()) m') :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)) c0MheapMallocSpec lkTcInitSpec
      (ctxRaw, envP, 0#64, safety, ()) m Q (fun _ _ _ _ => False) := by
  rcases hPre with ⟨hCtxNe, hStNe, hrtNe, henvNe0, hRecAr,
    mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, hPin0, hmCtxOps, hmF, hAF, hFrA, hmExt, hmEnv, hEnvPin, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hng, hngIdx, hm0⟩
  have hmUnp : (LkTwoZoneExtInv rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m := by
    have h1 := sep_mono (P := Eq mCtxOps) (fun _ hx => hx ▸ hmCtxOps)
      (by fperm hm0 : (Eq mCtxOps ⋆ _) m)
    fperm h1
  dsimp only [lkSfV2AllocTcSpec]
  rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold sfCtxMem at hmUnp; fperm hmUnp, ?_⟩
  rw [ite_eq_right hStNe]
  obtain ⟨⟨henvNe, _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ :=
    lkEnvLiveMemVerCov_to_ver hmEnv
  have hveq : ver = envVer := dc_cell64_det ⟨_, by fperm hmE⟩ hUpVer; subst ver
  obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
    (by fperm hmE : (cell64 (envP + 40#64) envVer ⋆ _) mEnv)
  have hmEnvSp : (cell64 (envP + 40#64) envVer ⋆ Eq mEnvRest) mEnv :=
    sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩
  have hComb := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmEnvSp) (by fperm hm0 : (Eq mEnv ⋆ _) m)
  dsimp only [lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envP, lkTcEnvVerTag envP envVer, envVer, _, by rw [ite_eq_right henvNe]; fperm hComb, ?_⟩
  have hMix : lkTcEnvVerTag envP envVer = lkSfMixEnvVer envP envVer := rfl
  simp only [hMix, ne_eq, not_true_eq_false, ↓reduceIte]
  refine ⟨rt, _, by fperm hm0, ?_⟩
  refine lkTwoZoneExt_malloc_buf (by fperm hm0) fun tcRaw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, htcExtNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom m1 ⟨hCtxNe, hStNe, hrtNe, henvNe0, hRecAr,
      mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      hHeq, hPin0, hmCtxOps, hmF, hAF, hFrA, hmExt, hmEnv, hEnvPin, hRaw, hSub, hdisjRE, hdisjRC,
        hdisjEC,
      hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, by fperm hm1⟩
  · dsimp only; rw [ite_eq_right htc0]
    have h120 : (120#64 : BitVec 64).toNat = 120 := rfl; rw [h120] at h120le
    have htc8 := dc_mkCfg_tc8Ne h120le hfitTc
    have hsp := dc_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
      (by omega) (by omega) (by fperm hm1 : (region tcRaw tcCap ⋆ _) m1)
    have hspUnp := sep_mono (P := Eq mCtxOps) (fun _ hx => hx ▸ hmCtxOps)
      (by fperm hsp : (Eq mCtxOps ⋆ _) m1)
    refine ⟨hooks, mrd, fuel, _, by unfold sfCtxMem at hspUnp; fperm hspUnp, ?_⟩
    obtain ⟨_, _⟩ := lkSfV2ClampMrd_bounds mrd
    obtain ⟨_, hflHi⟩ := lkSfV2ClampFuel_bounds fuel
    have hmrdNe0 : lkSfV2ClampMrd mrd ≠ 0#64 := fun h => by
      have h0 := (lkSfV2ClampMrd_bounds mrd).1
      have := congrArg BitVec.toNat h; simp at this; omega
    have hflNe0 : lkSfV2ClampFuel fuel ≠ 0#64 := fun h => by
      have h0 := (lkSfV2ClampFuel_bounds fuel).1
      have := congrArg BitVec.toNat h; simp at this; omega
    dsimp only [lkCps, lkTcInitSpec]
    refine ⟨0#64, _, by fperm hsp, fun m2 hm2 => ?_⟩
    rw [ite_eq_right hmrdNe0, ite_eq_right hflNe0] at hm2
    have hTcParts : rawBase tcRaw = none ∧ A_ext tcRaw = none ∧
        cs.bufLive tcRaw = none ∧ A tcRaw = none := by
      simp only [allocMapUnion_none_iff] at htcExtNone
      exact ⟨htcExtNone.1.1, htcExtNone.1.2.1, htcExtNone.1.2.2, htcExtNone.2⟩
    let cfg := v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
      htc8 hrtNe henvNe0 hRecAr
    let dyn0 : SfTcDyn :=
      { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
        maxRecD := lkSfV2ClampMrd mrd, fl := lkSfV2ClampFuel fuel, err := 0#32, pad := 0#32,
        d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hLocEq : (fun p => msLocRc dyn0 cs R_pin ngPfx p + R_ext p) =
        (fun p => (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) := by
      funext p; simp [msLocRc, diagRc, rcUnitOpt, dyn0]
    have hTotEq : (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull R_env R p) =
        (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
          rcFull R_env R p) := by
      funext p; rw [congrFun hLocEq p]
    have hAeq : allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
          (allocMapUnion A_ext cs.bufLive)) A =
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A).insert
          tcRaw tcCap := by
      funext q; by_cases hqt : q = tcRaw
      · subst hqt; simp [allocMapUnion, AllocMap.insert]
      · simp [allocMapUnion, AllocMap.insert, hqt]
    obtain ⟨mPack, m2Rest, huP, hdP, hmPack, hm2Rest⟩ := sep_iff.mp
      (by fperm hm2 : ((Eq mCtxOps ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆ _) m2)
    have hmSub : ∀ q, q ∈ mCtxOps → q ∈ mPack := fun q hq => by
      obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp hmPack
      rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hA ▸ hq))
    have hAF' : AllocFramedIn A mPack := fun q c hqc =>
      let ⟨h1, h2, h3, h4⟩ := hAF q c hqc; ⟨h1, h2, fun i hi => hmSub _ (h3 i hi), h4⟩
    have hFrA' : LkExtFramed A (Eq mPack) := fun q c hqc m0 hm0 =>
      hm0 ▸ hmSub q (hFrA q c hqc mCtxOps rfl)
    have hdisjRE' : ∀ p, rawBase.insert tcRaw tcCap p = none ∨ A_ext p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inr hTcParts.2.1
      · rw [AllocMap.insert_ne _ hp]; exact hdisjRE p
    have hdisjRC' : ∀ p, rawBase.insert tcRaw tcCap p = none ∨ cs.bufLive p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inr hTcParts.2.2.1
      · rw [AllocMap.insert_ne _ hp]; exact hdisjRC p
    have hdisjBA' : ∀ p, allocMapUnion (rawBase.insert tcRaw tcCap)
          (allocMapUnion A_ext cs.bufLive) p = none ∨ A p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inr hTcParts.2.2.2
      · simp only [allocMapUnion_none_iff, AllocMap.insert_ne _ hp]
        rcases hdisjBA p with h1 | h2
        · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1
        · exact Or.inr h2
    have hRaw' : RawBaseFramedIn cfg (rawBase.insert tcRaw tcCap) mEnv :=
      rawBaseFramedIn_insert_tc (dc_rawBase_to_cfg htc8 hrtNe henvNe0 hRecAr hRaw)
    have hInvEx : SfTcMemSafeInvAtMemReachEx cfg (rawBase.insert tcRaw tcCap) extInv
        H_sub R A (Eq mPack) 0 128 m2 := by
      refine ⟨mPack, mExt, mEnv, H_real, dyn0, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, [],
        rfl, hAF', hFrA', hmExt, ⟨hmEnv, hEnvPin, hPin0⟩, hRaw', hTotEq ▸ hSub, hdisjRE',
        hdisjRC', hdisjEC, hdisjBA', hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hTotEq ▸ hrc,
        hTotEq ▸ hLive, hcsWf, hflHi, fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl,
        Or.inl rfl, rfl, LiveLctxChainMemSafe.nil, Or.inl rfl, hng, hngIdx, ?_⟩
      rw [hAeq]
      have hm2' := sep_iff.mpr ⟨mPack, m2Rest, huP, hdP, rfl, hm2Rest⟩
      unfold msTcFixedMem; dsimp only [cfg, dyn0]; fperm hm2'
    have hNoFix : ∀ q c, rawBase q = some c → q ≠ stRaw →
        ∃ dyn ngP ngI m0, msTcFixedMem cfg dyn ngP ngI m0 ∧ q ∉ m0 := by
      intro q c hq hneSt
      have hqE : q ∈ mEnv := (hRaw q c hq).resolve_left hneSt
      have hmSep : (msTcFixedMem cfg dyn0 ngPfx ngIdx ⋆ (Eq mEnv ⋆
          (LkTwoZoneExtInv rt H_real LkPersistMap.empty
            (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
              (allocMapUnion A_ext cs.bufLive)) A) ⋆
           cs.mem stRaw ⋆ Eq mExt ⋆ Eq mPack))) m2 := by
        rw [hAeq]
        have hm2' := sep_iff.mpr ⟨mPack, m2Rest, huP, hdP, rfl, hm2Rest⟩
        unfold msTcFixedMem; dsimp only [cfg, dyn0]; fperm hm2'
      obtain ⟨m0, mR, _, hd0, hm0, hR⟩ := sep_iff.mp hmSep
      refine ⟨dyn0, ngPfx, ngIdx, m0, hm0, fun hq0 => ?_⟩
      have hqR : q ∈ mR := sep_mem_of_left hR fun _ he => he ▸ hqE
      have := ExtHashMap.mem_inter_iff.mpr ⟨hq0, hqR⟩
      rw [← ExtHashMap.inter_eq, hd0] at this; exact ExtHashMap.not_mem_empty this
    exact hOk tcRaw tcCap mCtxOps mF mPack m2 htc8 hrtNe henvNe0 hRecAr htc0 h120le hfitTc
      hTcParts.1 hTcParts.2.2.2 hNoFix hmF hmCtxOps hAF hFrA hmPack ⟨H_sub, hInvEx, hHeq⟩

private theorem dc_readErr_write_destroyFree
    {rt envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {H_pin : LkHeapMap} {envPin : Mem 64 → Prop} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {mCtxOps0 mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hNoFix : ∀ q c, rawBase q = some c → q ≠ stRaw →
      ∃ dyn ngP ngI m0, msTcFixedMem
        (v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr) dyn ngP ngI m0 ∧ q ∉ m0)
    (hmF0 : F mF0)
    (hmCtxOps0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps0)
    (hAF0 : AllocFramedIn A mCtxOps0) (hFrA0 : LkExtFramed A (Eq mCtxOps0))
    (hmPack0 : (Eq mCtxOps0 ⋆ region (tcRaw + 120#64) (tcCap - 120)) mPack)
    (hInv : SfTcMemSafeInvAtMemReachCleanEx
      (v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
        htc8 hrtNe henvNe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H R A (Eq mPack) 0 128 m)
    (hK : ∀ errRaw H' m', MsStep R_env R H H' →
      v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad (errFn errRaw)
        lkenv R_env H_pin envPin rawBase extInv H' R A F m' → K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW := by
  let cfg := v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
    htc8 hrtNe henvNe hRecAr
  rcases hInv with ⟨H_sub, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hmFEq, _, _, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
    hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, _hfl, _herr0,
    _hd1, _hd2, _hd3, hlen, hch, _hlp, hng, hngIdx, hm⟩, hHeq⟩
  cases hmFEq
  cases nodes with
  | cons _ _ => cases hlen
  | nil =>
    have hHead1 : dyn.head = 1#64 := match dyn.head, hch with | _, .nil => rfl
    refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
    obtain ⟨mBaseCO, mErr0, huCO, hdCO, hmBaseCO, hmErr0⟩ := sep_iff.mp (by fperm hmCtxOps0 :
      ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0) ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps0)
    obtain ⟨mSlk0, mRest0, huS, hdS, hmSlk0, hmRest0⟩ := sep_iff.mp (by
      have h0 := sep_mono (P := Eq mPack) (fun _ hx => hx ▸ hmPack0)
        (by fperm hm : (Eq mPack ⋆ _) m)
      fperm h0 : (region (tcRaw + 120#64) (tcCap - 120) ⋆
        (Eq mCtxOps0 ⋆ (LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt))) m)
    obtain ⟨mCO', mZRest, huZR, hdZR, hmCO', hmZRest⟩ := sep_iff.mp hmRest0
    subst hmCO'
    let mFullBase := mBaseCO.union (mSlk0.union mZRest)
    have hmErrSep : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
        Eq mBaseCO ⋆ Eq mSlk0 ⋆ Eq mZRest) m := by
      have hCO : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ Eq mBaseCO)
          mCtxOps0 := by
        have h := sep_iff.mpr ⟨mBaseCO, mErr0, huCO, hdCO, rfl, hmErr0⟩; fperm h
      have h1 := sep_iff.mpr ⟨mSlk0, mRest0, huS, hdS, rfl,
        sep_iff.mpr ⟨mCtxOps0, mZRest, huZR, hdZR, hCO, rfl⟩⟩
      fperm h1
    obtain ⟨mErrA, mRestB, huEB, hdEB, hmErrA, hmRestB⟩ := sep_iff.mp (by fperm hmErrSep :
      ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
       (Eq mBaseCO ⋆ Eq mSlk0 ⋆ Eq mZRest)) m)
    refine dc_writeOptU32_sameDom (mBase := mRestB)
      (sep_iff.mpr ⟨mErrA, mRestB, huEB, hdEB, hmErrA, rfl⟩) fun mW hsdW hmW => ?_
    have hmW2 := sep_mono (P := Eq mRestB) (fun _ hx => hx ▸ hmRestB)
      (by fperm hmW : (Eq mRestB ⋆ _) mW)
    obtain ⟨mCtxOpsW, mW1, huCW, hdCW, hmCtxOpsW0, hmW1⟩ := sep_iff.mp (by fperm hmW2 :
      (((if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)) ⋆ Eq mBaseCO) ⋆
       (Eq mSlk0 ⋆ Eq mZRest)) mW)
    have hsdCO : ∀ k, k ∈ mCtxOpsW ↔ k ∈ mCtxOps0 := fun k => by
      obtain ⟨mE1, mB1, hu1, _, hE1, hB1⟩ := sep_iff.mp hmCtxOpsW0
      subst hB1
      rw [← hu1, ← huCO, ExtHashMap.union_eq, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
      by_cases ho : outErr = 0#64
      · rw [ite_eq_left ho] at hE1 hmErr0
        have h1 := emp_iff.mp hE1; have h2 := emp_iff.mp hmErr0; subst h1; subst h2
        simp [or_comm]
      · rw [ite_eq_right ho] at hE1 hmErr0
        rw [dc_cell32_sameDom hE1 hmErr0 k, or_comm]
    have ⟨hAFW, hFrACOW⟩ := dc_allocFramed_sameDom hAF0 hFrA0 hsdCO
    have hmCtxOpsW : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) mCtxOpsW := by
      have h1 := sep_mono (P := Eq mBaseCO) (fun _ hx => hx ▸ hmBaseCO)
        (by fperm hmCtxOpsW0 : (Eq mBaseCO ⋆ _) mCtxOpsW)
      fperm h1
    obtain ⟨mPackW, mWRest, huPW, hdPW, hmPackW, hmWRest⟩ := sep_iff.mp (by
      have h1 := sep_iff.mpr ⟨mCtxOpsW, mW1, huCW, hdCW, rfl, hmW1⟩
      fperm h1 : ((Eq mCtxOpsW ⋆ Eq mSlk0) ⋆ Eq mZRest) mW)
    have hFrAW : LkExtFramed A (Eq mPackW) := fun q c hqc mx hmx => by
      subst hmx
      obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp hmPackW
      rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hA ▸ hFrACOW q c hqc mCtxOpsW rfl))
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
    have hAlg0 : LkAlgHeapInvLe 0 H_real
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
        LkAlgHeapInvLe 0 H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty A_tot ⋆
          (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq mPackW)) m0 →
        (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 →
          (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
          LkAlgHeapInvLe 0 H1 Rx →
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
      have h0 := sep_iff.mpr ⟨mPackW, mWRest, huPW, hdPW, rfl, hmWRest ▸ hmZRest⟩; fperm h0
    refine ⟨stRaw, rt, _, by unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack, ?_⟩
    dsimp only [lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
    refine ⟨stRaw, rt, dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack, fun m1 hm1 => ?_⟩
    have hm1Fixed : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot ⋆
        (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆
         Eq mPackW)) m1 := by
      unfold msTcFixedMem lkTypeCheckerMem; dsimp only [cfg, dynClr]; fperm hm1
    have hAlg0' : LkAlgHeapInvLe 0 H_real (fun p =>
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
    have hAlg1' : LkAlgHeapInvLe 0 H1 (fun p =>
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
    have hle1' : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
    have hle2' : LkHeapLeOn (HeapReach H1 (rcSupp R_base)) H1 H2 :=
      hle2.anti (heapReach_mono_root fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
    have hLiveB0 : ∀ q, rcSupp R_base q → LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by
        have hEq := congrFun hRtotEq q
        dsimp only [rcSupp, cfg, v2DrvAdMkCfg] at hq ⊢; rw [hEq]; omega)
    have hle13 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H3 :=
      UnivV2AccelTcPlugOps.plug_heapLeOn_trans
        (UnivV2AccelTcPlugOps.plug_heapLeOn_trans hle1' hle2') hle3
    have hsub13 : ∀ p o', H3 p = some o' → ∃ o0, H_real p = some o0 ∧ o'.pay = o0.pay :=
      fun p o3 h3 =>
        let ⟨o2, h2, e23⟩ := hsub3 p o3 h3
        let ⟨o1, h1, e12⟩ := hsub2 p o2 h2
        let ⟨o0, h0, e01⟩ := hsub1 p o1 h1
        ⟨o0, h0, e23.trans (e12.trans e01)⟩
    refine ⟨stRaw, rt, _, by unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4, ?_⟩
    dsimp only [lkCps, lkLctxDestroySpec]
    refine ⟨dyn.head, dyn.numIdx, 0#64, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
    refine Or.inr ?_
    dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by rw [hHead1]; decide))]
    refine ⟨dyn.lpP, hooks, _, by fperm hm5, fun m6 hm6 => ?_⟩
    have hm6Unp : (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
        region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW) m6 := by
      have h0 := sep_mono (P := Eq mPackW) (fun _ hx => hx ▸ hmPackW)
        (by fperm hm6 : (Eq mPackW ⋆ _) m6)
      have h0b := sep_mono (P := Eq mSlk0) (fun _ hx => hx ▸ hmSlk0)
        (by fperm h0 : (Eq mSlk0 ⋆ _) m6)
      have h1 : (lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety dyn.er 0#64 dyn.recD
            dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64 ⋆
            (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
             lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW)) m6 := by
        unfold lkTypeCheckerMem; fperm h0b
      have h2 := sep_mono (P := lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety dyn.er 0#64
          dyn.recD dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64)
        (P' := region tcRaw 120) (fun _ h => sfV2AdBridge_tcMem_to_region120 h) h1
      fperm h2
    have hspMrg : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
         lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW)) m6 := by fperm hm6Unp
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
    have hle13Env : LkHeapLeOn (HeapReach H_real (rcSupp R_env)) H_real H3 :=
      hle13.anti (heapReach_mono_root fun q hq => by
        dsimp only [rcSupp, R_base, rcFull] at hq ⊢; omega)
    have hEnv3 : lkEnvLiveMemVerCov H3 R_env envP envVer lkenv mEnv :=
      lkEnvLiveMemVerCov_mono_on hnd
        (fun q hq => hLiveB0 q (by dsimp only [rcSupp, R_base, rcFull] at hq ⊢; omega))
        hle13Env hmEnv.1
    have hPin3 : LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H3 :=
      UnivV2AccelTcPlugOps.plug_heapLeOn_trans hmEnv.2.2 hle13Env
    have hExt3 : extInv H3 R_ext A_ext mExt :=
      extMono (hle13.anti (heapReach_mono_root fun q hq => by
        dsimp only [rcSupp, R_base] at hq ⊢; omega)) hmExt
    have hcsWf3 : SfMemSafeCachesWf H3 R_pin cs :=
      sfMemSafeCachesWf_mono_on hnd
        (fun q hq => hLiveB0 q (by dsimp only [rcSupp, R_base] at hq ⊢; omega))
        (hle13.anti (heapReach_mono_root fun q hq => by
          dsimp only [rcSupp, R_base] at hq ⊢; omega)) hcsWf
    have hng3 : LiveNameIn H3 ngPfx pfxNm :=
      liveNameIn_mono_on (hle13.anti (heapReach_mono_root fun q hq => by
        dsimp only [rcSupp, R_base, rcUnit] at hq ⊢; omega))
        (heapClosed_reach _ _) (TwoZoneReach.root (by
          change 0 < (if ngPfx = 1#64 then 1 else 0) + _ + _ +
            (if ngPfx = ngPfx then 1 else 0) + _ + _
          simp only [↓reduceIte]; omega)) hng
    have hRawEnv : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv := fun q c hq => by
      by_cases hst : q = stRaw
      · exact Or.inl hst
      · have hne : q ≠ tcRaw := fun heq => by rw [heq, hrawTc] at hq; cases hq
        rcases hRaw q c (by rw [AllocMap.insert_ne _ hne]; exact hq) with hAll | hInE
        · obtain ⟨d0, np0, ni0, m0, hm0, hNot⟩ := hNoFix q c hq hst
          exact absurd (hAll d0 np0 ni0 m0 hm0) hNot
        · exact Or.inr hInE
    have hFrFree := sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64)
      (envP := envP) (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx) (R_rest := emp)
      hRawEnv (extFramed hExt3) hcsWf3 hFrACOW
    refine lkTwoZoneExt_free_buf htc0 (by omega) hAtotTc (hEraseEq.symm ▸ hFrFree)
      (by rw [sep_emp]; fperm hspMrg) fun m7 hm7 => ?_
    rw [hEraseEq, sep_emp] at hm7
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R_base) := by
      refine ⟨hAlg3.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
      obtain ⟨o0, h0, heqP⟩ := hsub13 p o hp
      have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
      have hBackAll : ∀ q, HeapReach H3 (rcSupp R_base) q → HeapReach H_real (rcSupp R_base) q := by
        intro q hq
        induction hq with
        | root hrt => exact TwoZoneReach.root hrt
        | step _ hedge ih =>
          refine TwoZoneReach.step ih ?_
          rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩,
            hmem⟩ |
            ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · obtain ⟨ox0, hox0, heqPx⟩ := hsub13 _ ox hox
            obtain ⟨ox', hox', _, ht', hot', _⟩ := hle13 _ ox0 ih hox0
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
      have hr0 : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
          rcFull R_env R q)) p :=
        heapReach_mono_root (fun q hq => by
          have hEq := congrFun hRtotEq q
          dsimp only [rcSupp] at hq ⊢; rw [hEq]; omega) p (hBackAll p hr)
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
    exact hK dyn.err (lkHeapMaskTwoZone H3_sub) m7 hms03
      ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
       mCtxOpsW, mF0, mExt, mEnv, H3_sub, H3, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
       rfl, hPin3, hmCtxOpsW, hmF0, hAFW, hFrACOW, hExt3, hEnv3, hmEnv.2.1, hRawEnv, hSub3,
       hdisjRE0, hdisjRC0, hdisjEC, hdisjBA0, hAlg3.1, hAlg3.2.1, hAlg3.2.2.1,
       hAlg3.2.2.2.1, hAlg3.2.2.2.2.1, hAlg3.2.2.2.2.2.1, hAlg3.2.2.2.2.2.2.1,
       hAlg3.2.2.2.2.2.2.2, hcsWf3, hng3, hngIdx, by fperm hm7⟩

private theorem dc_oom_write {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {H_pin : LkHeapMap} {envPin : Mem 64 → Prop} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {K : Mem 64 → Prop}
    (hPre : v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env H_pin envPin rawBase extInv H R A F m)
    (hK : ∀ m', v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad 15#32
      lkenv R_env H_pin envPin rawBase extInv H R A F m' → K m') :
    sfWriteOptU32 outErr 15#32 m K := by
  rcases hPre with ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, hPin0, hmCtxOps, hmF, hAF, hFrA, hmExt, hmEnv, hEnvPin, hRaw, hSub, hdisjRE, hdisjRC,
      hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  obtain ⟨mBaseCO, mErr0, huCO, hdCO, hmBaseCO, hmErr0⟩ := sep_iff.mp (by fperm hmCtxOps :
    ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF) ⋆
     (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps)
  obtain ⟨mCO', mZRest, huZR, hdZR, hmCO', hmZRest⟩ := sep_iff.mp (by fperm hm0 :
    (Eq mCtxOps ⋆ (LkTwoZoneExtInv rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt)) m)
  subst hmCO'
  have hmErrSep : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
      (Eq mBaseCO ⋆ Eq mZRest)) m := by
    have hCO : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ Eq mBaseCO)
        mCtxOps := by
      have h := sep_iff.mpr ⟨mBaseCO, mErr0, huCO, hdCO, rfl, hmErr0⟩; fperm h
    have h1 := sep_iff.mpr ⟨mCtxOps, mZRest, huZR, hdZR, hCO, rfl⟩; fperm h1
  obtain ⟨mErrA, mRestB, huEB, hdEB, hmErrA, hmRestB⟩ := sep_iff.mp hmErrSep
  refine dc_writeOptU32_sameDom (mBase := mRestB)
    (sep_iff.mpr ⟨mErrA, mRestB, huEB, hdEB, hmErrA, rfl⟩) fun mW _ hmW => ?_
  have hmW2 := sep_mono (P := Eq mRestB) (fun _ hx => hx ▸ hmRestB) (by fperm hmW : (Eq mRestB ⋆
    _) mW)
  obtain ⟨mCtxOpsW, mW1, huCW, hdCW, hmCtxOpsW0, hmW1⟩ := sep_iff.mp (by fperm hmW2 :
    (((if outErr = 0#64 then emp else cell (t := i32) outErr 15#32) ⋆ Eq mBaseCO) ⋆ Eq mZRest) mW)
  have hsdCO : ∀ k, k ∈ mCtxOpsW ↔ k ∈ mCtxOps := fun k => by
    obtain ⟨mE1, mB1, hu1, _, hE1, hB1⟩ := sep_iff.mp hmCtxOpsW0
    subst hB1
    rw [← hu1, ← huCO, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    by_cases ho : outErr = 0#64
    · rw [ite_eq_left ho] at hE1 hmErr0
      have h1 := emp_iff.mp hE1; have h2 := emp_iff.mp hmErr0; subst h1; subst h2; simp [or_comm]
    · rw [ite_eq_right ho] at hE1 hmErr0
      rw [dc_cell32_sameDom hE1 hmErr0 k, or_comm]
  have ⟨hAFW, hFrAW⟩ := dc_allocFramed_sameDom hAF hFrA hsdCO
  have hmCtxOpsW : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr 15#32)) mCtxOpsW := by
    have h1 := sep_mono (P := Eq mBaseCO) (fun _ hx => hx ▸ hmBaseCO)
      (by fperm hmCtxOpsW0 : (Eq mBaseCO ⋆ _) mCtxOpsW)
    fperm h1
  have hmWFinal : (LkTwoZoneExtInv rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW) mW := by
    have h1 := sep_iff.mpr ⟨mCtxOpsW, mW1, huCW, hdCW, rfl, hmW1 ▸ hmZRest⟩; fperm h1
  exact hK mW ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mCtxOpsW, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, hPin0, hmCtxOpsW, hmF, hAFW, hFrAW, hmExt, hmEnv, hEnvPin, hRaw, hSub, hdisjRE, hdisjRC,
      hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hmWFinal⟩

private theorem dc_ad_2step {stepCost minFloor maxB : Nat}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB) :
    minFloor + 2 * stepCost ≤ maxB := by
  have h1 : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; omega
  have := Nat.mul_le_mul_right stepCost h1; omega

private theorem dc_reachClean_live {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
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

private theorem dc_msStep_r {R_env R : BitVec 64 → Nat} {H H2 H3 : LkHeapMap} {r : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hLive : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H q)
    (h12 : MsStep R_env R H H2)
    (h23 : MsStep R_env (if r = 0#64 then R else rcAdd1 R r) H2 H3) : MsStep R_env R H H3 := by
  by_cases hr0 : r = 0#64
  · rw [ite_eq_left hr0] at h23; exact msStep_trans hnd hLive h12 h23
  · rw [ite_eq_right hr0] at h23; exact msStep_trans hnd hLive h12 (msStep_weaken_add1 h23)

private theorem dc_ad_bool_tail
    {rt envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr r : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {H_pin : LkHeapMap} {envPin : Mem 64 → Prop} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H H2 : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {mCtxOps0 mF0 mPack m2 : Mem 64} {Q : Post [i32]}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hNoFix : ∀ q c, rawBase q = some c → q ≠ stRaw →
      ∃ dyn ngP ngI m0, msTcFixedMem
        (v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr) dyn ngP ngI m0 ∧ q ∉ m0)
    (hmF0 : F mF0)
    (hmCtxOps0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps0)
    (hAF0 : AllocFramedIn A mCtxOps0) (hFrA0 : LkExtFramed A (Eq mCtxOps0))
    (hmPack : (Eq mCtxOps0 ⋆ region (tcRaw + 120#64) (tcCap - 120)) mPack)
    (hndH : LkHeapNoDanglingH H) (hLiveH : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H q)
    (hms12 : MsStep R_env R H H2)
    (hInv2 : SfTcMemSafeInvAtMemReachCleanEx
      (v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
        htc8 hrtNe henvNe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H2 R A (Eq mPack) 0 128 m2)
    (hOut : ∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
      v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
        lkenv R_env H_pin envPin rawBase extInv H' R A F m' → Q (ret, ()) m') :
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
    exact dc_readErr_write_destroyFree (extInv := extInv) extMono extFramed
      (errFn := fun e0 => if lkSfTcErrToAdErr e0 = 0#32 then 13#32 else lkSfTcErrToAdErr e0)
      hCtxNe hStNe htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix
      hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv2 fun errRaw H3 m3 hms23 hm3 =>
        hOut 0#32 (if lkSfTcErrToAdErr errRaw = 0#32 then 13#32 else lkSfTcErrToAdErr errRaw)
          H3 m3 (Or.inl rfl) (msStep_trans hndH hLiveH hms12 hms23) hm3
  · rw [ite_eq_right hr2]
    obtain ⟨_, _, _, hW⟩ := dc_readErr_write_destroyFree (extInv := extInv) extMono extFramed
      (errFn := fun _ => 0#32)
      hCtxNe hStNe htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix
      hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv2 fun _ H3 m3 hms23 hm3 =>
        hOut (if r = 1#32 then 1#32 else 0#32) 0#32 H3 m3
          (by by_cases hr1 : r = 1#32 <;> simp [hr1])
          (msStep_trans hndH hLiveH hms12 hms23) hm3
    exact hW

/-! ## 3. ALL-4 Real-Driver V2 TC Adapters Over `v2DrvAdCtxPreInv` (`A_co` + `H_pin`) -/

public section

/-- **Real-Driver `ctxRaw`/`opsRaw`-Framed & Unmasked-`H_pin` ALL-4 V2 TC Adapters
(`lkSfV2Ad4_budgetApi_Γ1b_v2Drv_ctx`):**
wires `sfMemSafeAccelReachExtOk_v2Drv_kissat_live` directly into ALL `4` V2 TC adapters over
`v2DrvAdCtxPreInv` with `A` framed in `mCtxOps` AND unmasked `LkHeapLeOn` on `H_pin` (**ZERO
25-`.Has`, ZERO `hΓ₀`, ZERO `hΓ1b`, ZERO `hJitExec`**!). -/
theorem lkSfV2Ad4_budgetApi_Γ1b_v2Drv_ctx
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ Ψ1b : CodeSpecEnv)
    (hΨM : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, Env.QuotProofs.SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev csH pExec : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat} {H_pin : LkHeapMap}
    {envPin : Mem 64 → Prop}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter : AllocMap} {mTbl : Mem 64} {F_outer : Mem 64 → Prop}
    (hPinCl : ∀ mA mB, envPin mA → UnivV2LoopAlignDriverRoPin.v2EnvCacheMut envP mA mB → envPin mB)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X) :
    let extInv := v2KissatExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx
      nbTrig nbCtx pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer 0#32
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
        lkenv R_env H_pin envPin rawBase extInv H R A F m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env H_pin envPin rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F m' →
        Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
        lkenv R_env H_pin envPin rawBase extInv H R A F m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env H_pin envPin rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F m' →
        Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
        lkenv R_env H_pin envPin rawBase extInv H R A F m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env H_pin envPin rawBase extInv H' R A F m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
        lkenv R_env H_pin envPin rawBase extInv H R A F m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        v2DrvAdCtxPreInv rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env H_pin envPin rawBase extInv H' R A F m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) := by
  let extInv := v2KissatExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer 0#32
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (dc_ad_2step hB)
  have hAcc : ∀ {safety : BitVec 32} tcRaw tcCap htc8 hrtNe henvNe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv :=
    fun tcRaw tcCap htc8 hrtNe henvNe hRecAr hHk0 =>
      sfMemSafeAccelReachExtOk_v2Drv_kissat_live apiPlain ro Ψ_inner Ψ hΨM hΨNb hCkM hDqM
        (v2DrvAdMkCfg rt envP envVer stRaw tcRaw hooks _ lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr)
        (rawBase.insert tcRaw tcCap) rfl hBP hPresPlain hMonoPlain hPresΨ hHk0 hCb0 hCb hPinCl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `lk_sf_v2_ad_check`
    intro safety oldErr e lps outErr H R A F eE lpV m Q hPre he hRe hlp hRlp hOut
    let S_ck : Spec [i64, i64, i64] [i64] := fun (tc, e0, lp0, ()) m0 Q0 _ =>
      ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
        (henvNe : envP ≠ 0#64)
        (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
          rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
        let cfg := v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
          (Eq mPack) 0 128 m0 ∧
        LiveExprIn H e0 eE ∧ RcReachMs R_env R H e0 ∧
        LiveLpsIn H lp0 lpV ∧ HeapReach H (rcSupp R_env) lp0 ∧
        ∀ r H' m', MsStep R_env R H H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H'
            (if r = 0#64 then R else rcAdd1 R r) A (Eq mPack) 0 128 m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q0 (r, ()) m'
    have hS_ck : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
        "lk_tc_check" S_ck := by
      rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q0 _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv, he0, hre0, hlp0, hrlp0, hk0⟩
      dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
      exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
        (v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr)
        (rawBase.insert tc tcCap) extInv (fun hle h => v2KissatExtInv_mono hle h)
        (fun h => v2KissatExtInv_framed h) hΨM1 hΨLe
        (hAcc tc tcCap htc8 hrtNe henvNe hRecAr) hB).1
        (Nat.le_refl 128) hInv he0 hre0 hlp0 hrlp0 hk0
    have hS_ckM : Env.QuotProofs.SpecMono S_ck := by
      rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q1 Q2 _ _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
      exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5,
        fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
    apply sfV2AdTcEnv_has_ad_check ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
      lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ckM
      (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ck
    have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
    dsimp only [lkSfAdExprCbSpec]
    refine dc_allocTc_to_reachCleanEx hPre
      (fun m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact dc_oom_write hm1 fun m2 hm2 =>
          hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h)
            (by rw [ite_eq_left rfl]; exact hm2))
      fun tcRaw tcCap mCtxOps0 mF0 mPack m1 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc
        hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
    dsimp only; rw [ite_eq_right htc0]
    refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv1, he, hRe, hlp, hRlp,
      fun r H2 m2 hms12 hInv2 hrE2 => ?_⟩
    refine dc_readErr_write_destroyFree (extInv := extInv)
      (fun hle h => v2KissatExtInv_mono hle h) (fun h => v2KissatExtInv_framed h)
      (errFn := fun e0 => if r = 0#64 ∧
        lkSfTcErrToAdErr e0 = 0#32 then 13#32 else lkSfTcErrToAdErr e0)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix
      hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv2 fun errRaw H3 m3 hms23 hm3 =>
        hOut r (if r = 0#64 ∧
          lkSfTcErrToAdErr errRaw = 0#32 then 13#32 else lkSfTcErrToAdErr errRaw)
          H3 m3 (dc_msStep_r (msReachClean_to_noDangling hInv1) (dc_reachClean_live hInv1) hms12
            hms23)
          (fun hr0 => let ⟨rE, hre⟩ := hrE2 hr0; ⟨rE, liveExprIn_mono_on hms23
            (heapClosed_reach _ _) (TwoZoneReach.root (by
              rw [ite_eq_right hr0]; dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)) hre⟩) hm3
  · -- 2. `lk_sf_v2_ad_ensure_sort`
    intro safety oldErr se oe outErr H R A F seE m Q hPre hse hRse hoeL hRoe hOut
    let S_es : Spec [i64, i64, i64] [i64] := fun (tc, e0, s0, ()) m0 Q0 _ =>
      ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
        (henvNe : envP ≠ 0#64)
        (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
          rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
        let cfg := v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
          (Eq mPack) 0 128 m0 ∧
        LiveExprIn H e0 seE ∧ RcReachMs R_env R H e0 ∧
        LkLiveObjAtH H s0 ∧ (s0 = 0#64 ∨ RcReachMs R_env R H s0) ∧
        ∀ r H' m', MsStep R_env R H H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H'
            (if r = 0#64 then R else rcAdd1 R r) A (Eq mPack) 0 128 m' →
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q0 (r, ()) m'
    have hS_es : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
        "lk_tc_ensure_sort" S_es := by
      rintro ⟨tc, e0, s0, ⟨⟩⟩ m0 Q0 _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv, he0, hre0, hs0, hrs0, hk0⟩
      dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
      exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
        (v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr)
        (rawBase.insert tc tcCap) extInv (fun hle h => v2KissatExtInv_mono hle h)
        (fun h => v2KissatExtInv_framed h) hΨM1 hΨLe
        (hAcc tc tcCap htc8 hrtNe henvNe hRecAr) hB).2.1
        (Nat.le_refl 128) hInv he0 hre0 hs0 hrs0 hk0
    have hS_esM : Env.QuotProofs.SpecMono S_es := by
      rintro ⟨tc, e0, s0, ⟨⟩⟩ m0 Q1 Q2 _ _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
      exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5,
        fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
    apply sfV2AdTcEnv_has_ad_ensure_sort ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
      lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_esM
      (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_es
    have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
    dsimp only [lkSfAdExprCbSpec]
    refine dc_allocTc_to_reachCleanEx hPre
      (fun m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact dc_oom_write hm1 fun m2 hm2 =>
          hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h)
            (by rw [ite_eq_left rfl]; exact hm2))
      fun tcRaw tcCap mCtxOps0 mF0 mPack m1 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc
        hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
    dsimp only; rw [ite_eq_right htc0]
    refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv1, hse, hRse, hoeL, hRoe,
      fun r H2 m2 hms12 hInv2 hrE2 => ?_⟩
    refine dc_readErr_write_destroyFree (extInv := extInv)
      (fun hle h => v2KissatExtInv_mono hle h) (fun h => v2KissatExtInv_framed h)
      (errFn := fun e0 => if r = 0#64 ∧
        lkSfTcErrToAdErr e0 = 0#32 then 7#32 else lkSfTcErrToAdErr e0)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix
      hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv2 fun errRaw H3 m3 hms23 hm3 =>
        hOut r (if r = 0#64 ∧ lkSfTcErrToAdErr errRaw = 0#32 then 7#32 else lkSfTcErrToAdErr errRaw)
          H3 m3 (dc_msStep_r (msReachClean_to_noDangling hInv1) (dc_reachClean_live hInv1) hms12
            hms23)
          (fun hr0 => let ⟨uE, hre⟩ := hrE2 hr0; ⟨uE, liveExprIn_mono_on hms23
            (heapClosed_reach _ _) (TwoZoneReach.root (by
              rw [ite_eq_right hr0]; dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)) hre⟩) hm3
  · -- 3. `lk_sf_v2_ad_is_prop`
    intro safety oldErr ty outErr H R A F tyE m Q hPre hty hRty hOut
    let S_ip : Spec [i64, i64] [i32] := fun (tc, e0, ()) m0 Q0 _ =>
      ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
        (henvNe : envP ≠ 0#64)
        (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
          rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
        let cfg := v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
          (Eq mPack) 0 128 m0 ∧
        LiveExprIn H e0 tyE ∧ RcReachMs R_env R H e0 ∧
        ∀ res H' m', MsStep R_env R H H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H' R A
            (Eq mPack) 0 128 m' → Q0 (res, ()) m'
    have hS_ip : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
        "lk_tc_is_prop" S_ip := by
      rintro ⟨tc, e0, ⟨⟩⟩ m0 Q0 _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv, he0, hre0, hk0⟩
      dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
      exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
        (v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr)
        (rawBase.insert tc tcCap) extInv (fun hle h => v2KissatExtInv_mono hle h)
        (fun h => v2KissatExtInv_framed h) hΨM1 hΨLe
        (hAcc tc tcCap htc8 hrtNe henvNe hRecAr) hB).2.2.1
        (Nat.le_refl 128) hInv he0 hre0 fun res H' m' hms hInv' _ => hk0 res H' m' hms hInv'
    have hS_ipM : Env.QuotProofs.SpecMono S_ip := by
      rintro ⟨tc, e0, ⟨⟩⟩ m0 Q1 Q2 _ _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, hk⟩ hi
      exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3,
        fun res H' m' a b => hi _ _ (hk res H' m' a b)⟩
    apply sfV2AdTcEnv_has_ad_is_prop ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
      lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ipM
      (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ip
    have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
    dsimp only [lkSfAdIsPropSpec]
    refine dc_allocTc_to_reachCleanEx hPre
      (fun m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact dc_oom_write hm1 fun m2 hm2 =>
          hOut 0#32 15#32 H m2 (Or.inl rfl) (msStep_refl R_env R H) hm2)
      fun tcRaw tcCap mCtxOps0 mF0 mPack m1 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc
        hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
    dsimp only; rw [ite_eq_right htc0]
    refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv1, hty, hRty,
      fun r H2 m2 hms12 hInv2 => dc_ad_bool_tail (extInv := extInv)
        (fun hle h => v2KissatExtInv_mono hle h) (fun h => v2KissatExtInv_framed h)
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix
        hmF0 hmCtxOps0 hAF0 hFrA0 hmPack (msReachClean_to_noDangling hInv1)
        (dc_reachClean_live hInv1) hms12 hInv2 hOut⟩
  · -- 4. `lk_sf_v2_ad_is_def_eq`
    intro safety oldErr t s outErr H R A F tE sE m Q hPre ht hRt hs hRs hOut
    let S_de : Spec [i64, i64, i64] [i32] := fun (tc, t0, s0, ()) m0 Q0 _ =>
      ∃ (tcCap : Nat) (mPack : Mem 64) (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64)
        (henvNe : envP ≠ 0#64)
        (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
          rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
        let cfg := v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr
        SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H R A
          (Eq mPack) 0 128 m0 ∧
        LiveExprIn H t0 tE ∧ RcReachMs R_env R H t0 ∧
        LiveExprIn H s0 sE ∧ RcReachMs R_env R H s0 ∧
        ∀ res H' m', MsStep R_env R H H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tc tcCap) extInv H' R A
            (Eq mPack) 0 128 m' → Q0 (res, ()) m'
    have hS_de : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
        "lk_tc_is_def_eq" S_de := by
      rintro ⟨tc, t0, s0, ⟨⟩⟩ m0 Q0 _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv, ht0, hrt0, hs0, hrs0, hk0⟩
      dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
      exact (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro
        (v2DrvAdMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env H_pin envPin
          htc8 hrtNe henvNe hRecAr)
        (rawBase.insert tc tcCap) extInv (fun hle h => v2KissatExtInv_mono hle h)
        (fun h => v2KissatExtInv_framed h) hΨM1 hΨLe
        (hAcc tc tcCap htc8 hrtNe henvNe hRecAr) hB).2.2.2.1
        (Nat.le_refl 128) hInv ht0 hrt0 hs0 hrs0 hk0
    have hS_deM : Env.QuotProofs.SpecMono S_de := by
      rintro ⟨tc, t0, s0, ⟨⟩⟩ m0 Q1 Q2 _ _
        ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
      exact ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5,
        fun res H' m' a b => hi _ _ (hk res H' m' a b)⟩
    apply sfV2AdTcEnv_has_ad_is_def_eq ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
      lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_deM
      (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_de
    have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
    dsimp only [lkSfAdIsDefEqSpec]
    refine dc_allocTc_to_reachCleanEx hPre
      (fun m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact dc_oom_write hm1 fun m2 hm2 =>
          hOut 0#32 15#32 H m2 (Or.inl rfl) (msStep_refl R_env R H) hm2)
      fun tcRaw tcCap mCtxOps0 mF0 mPack m1 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc
        hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
    dsimp only; rw [ite_eq_right htc0]
    refine ⟨tcCap, mPack, htc8, hrtNe, henvNe, hRecAr, hInv1, ht, hRt, hs, hRs,
      fun r H2 m2 hms12 hInv2 => dc_ad_bool_tail (extInv := extInv)
        (fun hle h => v2KissatExtInv_mono hle h) (fun h => v2KissatExtInv_framed h)
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix
        hmF0 hmCtxOps0 hAF0 hFrA0 hmPack (msReachClean_to_noDangling hInv1)
        (dc_reachClean_live hInv1) hms12 hInv2 hOut⟩

end

#assert_std3 v2DrvAdMkCfg
#assert_std3 v2DrvAdCtxPreInv
#assert_std3 lkSfV2Ad4_budgetApi_Γ1b_v2Drv_ctx

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4Ctx
