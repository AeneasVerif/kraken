/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Native-Acceleration & Live-Hook TC Total Safety — Base Invariants & Core WPs
(`SingleFile/UnivV2AccelTcSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) foundational layer for V2
native-acceleration callbacks and live-hook Pass-2 Mode-V TypeChecker adapters:

1. **V2 Spatial Predicates & Cache-Buffer Raw Map (`lkSfV2AccelCtxMem`, `SfV2EnvSameCore`,
   `SfV2RootsIn`, `sfV2DecodeTcBufLive`):**
   - Exact 16-byte layout of `LkSfV2AccelCtx` (`mctx`, `nb_ctx`).
   - Exact `AllocMap` of raw `MultiHeap` cache buffers owned by `LkDecodeTcStateData` with
     `sfV2DecodeTcBufLive_extFramed`.
2. **Unified V2 Accelerator Context Invariant (`SfV2AccelCtxInv`) & `extInv` (`SfV2AccelExtInv`):**
   - Combines `MR 119`'s `SfNativeBinTableMem` + 56-byte `LkSfNativeBinTrig` + `LkSfNativeBinCtx`
     + `LkSfModeVCtx` + shared Pass-1 `mvTc` + shared `univPinArrayMem` + `LkSfV2AccelCtx`
     matching `KernelV2.lean`'s concrete `blk` layout byte-for-byte.
   - `SfV2AccelExtInv` matches `extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop`
     with pinned `lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej`, proving both
     `sfV2AccelExtInv_mono` and `sfV2AccelExtInv_framed`!
3. **Parametric V2 JIT / CoreVM Executor Contract (`SfV2JitExecSafe`):**
   - Architecture-free contract supporting BOTH `lk_sf_corevm_exec_cb` (unconditionally discharged
     in `UnivV2AccelTcSafeCbCoreVm` via `lkSfCoreVmExecCbExt_total_safe_reach` &
     `sfV2JitExecSafe_corevm`) AND any safe `jit_exec_fn` contract matching `JitWpX64`!
4. **Core V2 `SimpleInductV2` Helper WPs (`lk_sf_v2_tc_err_to_ad_err_wp`,
   `lk_sf_v2_sync_ctx_env_wp`, `lk_sf_v2_alloc_tc_wp`, `lk_sf_v2_free_tc_wp`):**
   - Explicit `(64, 128)` budget clamping in `lkSfV2AllocTcSpec` (`lk_sf_v2_clamp_mrd`,
     `lk_sf_v2_clamp_fuel`) ready for `SfL2BudgetApi` at `M = 0, fl = 128`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec
open Kernel SimpleInductV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeDec
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVRootedCbSafeBase UnivModeVRootedCbSafeGate4
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem v2b_mem_union_left {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m1) : q ∈ m := by
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h

private theorem v2b_mem_union_right {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m2) : q ∈ m := by
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr h

private theorem v2b_mapSlot_to_region24 {q : BitVec 64} {s : LkExprMapSlot} {m : Mem 64}
    (h : s.atPtr q m) : region q 24 m := by
  unfold LkExprMapSlot.atPtr at h
  have a0 := sep_mono (P := cell64 q s.key) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm h : (cell64 q s.key ⋆ (cell64 (q + 8#64) s.val ⋆
      cell (t := i32) (q + 16#64) s.kh ⋆ cell (t := i32) (q + 20#64) s.st)) m)
  have a1 := sep_mono (P := cell64 (q + 8#64) s.val) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a0 : (cell64 (q + 8#64) s.val ⋆ (region q 8 ⋆
      cell (t := i32) (q + 16#64) s.kh ⋆ cell (t := i32) (q + 20#64) s.st)) m)
  have a2 := sep_mono (P := cell (t := i32) (q + 16#64) s.kh)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a1 : (cell (t := i32) (q + 16#64) s.kh ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      cell (t := i32) (q + 20#64) s.st)) m)
  have a3 := sep_mono (P := cell (t := i32) (q + 20#64) s.st)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a2 : (cell (t := i32) (q + 20#64) s.st ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      region (q + 16#64) 4)) m)
  have m16 : (region q 16 ⋆ (region (q + 16#64) 4 ⋆ region (q + 20#64) 4)) m := by
    have h0 := region_merge_eq (a := q) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide)
    rw [← h0]; fperm a3
  have m20 : (region q 20 ⋆ region (q + 20#64) 4) m := by
    have h0 := region_merge_eq (a := q) (n1 := 16) (n2 := 4) (n := 20) (by decide) (by decide)
    rw [← h0]; fperm m16
  have h24 := region_merge_eq (a := q) (n1 := 20) (n2 := 4) (n := 24) (by decide) (by decide)
  rw [← h24]; exact m20

private theorem v2b_mapSlots_to_region {base : BitVec 64} :
    ∀ (xs : List LkExprMapSlot) {m : Mem 64}, xs.length * 24 ≤ 2 ^ 64 →
      lkExprMapSlotsMem base xs m → region base (xs.length * 24) m
  | [], _, _, hm => by simpa [lkExprMapSlotsMem, region_zero] using hm
  | x :: xs, m, hfit, hm => by
    simp only [lkExprMapSlotsMem, List.length_cons] at hm hfit ⊢
    have h1 := sep_mono (fun _ hx => v2b_mapSlot_to_region24 hx) hm
    have h2 := sep_mono_r (fun _ hxs => v2b_mapSlots_to_region xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 24) (n2 := xs.length * 24)
      (n := (xs.length + 1) * 24) (by omega) hfit
    rwa [← hmg]

private theorem v2b_psetSlot_to_region32 {q : BitVec 64} {s : LkExprPsetSlot} {m : Mem 64}
    (h : s.atPtr q m) : region q 32 m := by
  unfold LkExprPsetSlot.atPtr at h
  have a0 := sep_mono (P := cell64 q s.a) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm h : (cell64 q s.a ⋆ (cell64 (q + 8#64) s.b ⋆
      cell (t := i32) (q + 16#64) s.ha ⋆ cell (t := i32) (q + 20#64) s.hb ⋆
      cell64 (q + 24#64) s.st)) m)
  have a1 := sep_mono (P := cell64 (q + 8#64) s.b) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a0 : (cell64 (q + 8#64) s.b ⋆ (region q 8 ⋆
      cell (t := i32) (q + 16#64) s.ha ⋆ cell (t := i32) (q + 20#64) s.hb ⋆
      cell64 (q + 24#64) s.st)) m)
  have a2 := sep_mono (P := cell (t := i32) (q + 16#64) s.ha)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a1 : (cell (t := i32) (q + 16#64) s.ha ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      cell (t := i32) (q + 20#64) s.hb ⋆ cell64 (q + 24#64) s.st)) m)
  have a3 := sep_mono (P := cell (t := i32) (q + 20#64) s.hb)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a2 : (cell (t := i32) (q + 20#64) s.hb ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      region (q + 16#64) 4 ⋆ cell64 (q + 24#64) s.st)) m)
  have a4 := sep_mono (P := cell64 (q + 24#64) s.st) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a3 : (cell64 (q + 24#64) s.st ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      region (q + 16#64) 4 ⋆ region (q + 20#64) 4)) m)
  have m16 : (region q 16 ⋆ (region (q + 16#64) 4 ⋆
      region (q + 20#64) 4 ⋆ region (q + 24#64) 8)) m := by
    have h0 := region_merge_eq (a := q) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide)
    rw [← h0]; fperm a4
  have m20 : (region q 20 ⋆ (region (q + 20#64) 4 ⋆ region (q + 24#64) 8)) m := by
    have h0 := region_merge_eq (a := q) (n1 := 16) (n2 := 4) (n := 20) (by decide) (by decide)
    rw [← h0]; fperm m16
  have m24 : (region q 24 ⋆ region (q + 24#64) 8) m := by
    have h0 := region_merge_eq (a := q) (n1 := 20) (n2 := 4) (n := 24) (by decide) (by decide)
    rw [← h0]; fperm m20
  have h32 := region_merge_eq (a := q) (n1 := 24) (n2 := 8) (n := 32) (by decide) (by decide)
  rw [← h32]; exact m24

private theorem v2b_psetSlots_to_region {base : BitVec 64} :
    ∀ (xs : List LkExprPsetSlot) {m : Mem 64}, xs.length * 32 ≤ 2 ^ 64 →
      lkExprPsetSlotsMem base xs m → region base (xs.length * 32) m
  | [], _, _, hm => by simpa [lkExprPsetSlotsMem, region_zero] using hm
  | x :: xs, m, hfit, hm => by
    simp only [lkExprPsetSlotsMem, List.length_cons] at hm hfit ⊢
    have h1 := sep_mono (fun _ hx => v2b_psetSlot_to_region32 hx) hm
    have h2 := sep_mono_r (fun _ hxs => v2b_psetSlots_to_region xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs.length * 32)
      (n := (xs.length + 1) * 32) (by omega) hfit
    rwa [← hmg]

private theorem v2b_map_mem_es {d : LkDecodeExprMapData} {st : DecodeSt} {mp : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st mp m) : d.es ∈ m := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm; rcases hm with ⟨hslen, hfit24, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprMapSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) ⋆
       lkExprMapMem mp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprMapSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := v2b_mapSlots_to_region d.slots (by omega) hs; rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

private theorem v2b_pset_mem_es {d : LkDecodeExprPsetData} {st : DecodeSt} {sp : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st sp m) : d.es ∈ m := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm; rcases hm with ⟨hslen, hfit32, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprPsetSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
       lkExprPsetMem sp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprPsetSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := v2b_psetSlots_to_region d.slots (by omega) hs; rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

private theorem v2b_allocMapUnion_extFramed {A1 A2 : AllocMap} {P1 P2 : Mem 64 → Prop}
    (h1 : LkExtFramed A1 P1) (h2 : LkExtFramed A2 P2) :
    LkExtFramed (allocMapUnion A1 A2) (P1 ⋆ P2) := by
  intro q c hq m hm
  obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hm
  unfold allocMapUnion at hq
  cases hA1 : A1 q with
  | some c1 =>
    rw [hA1] at hq; cases hq
    exact v2b_mem_union_left hu (h1 q c hA1 m1 hm1)
  | none =>
    rw [hA1] at hq
    exact v2b_mem_union_right hu (h2 q c hq m2 hm2)

private theorem v2b_exprMap_preserve {d : LkDecodeExprMapData} {st st' : DecodeSt}
    {mp : BitVec 64} {m : Mem 64} {roots : Bag} {KeepRaw : BitVec 64 → Prop}
    (hInv : UnivDeclStepTotalSafeBase.sfSafeExprMapInv st d) (hm : d.mem st mp m)
    (hBag : ∀ q, 0 < d.bag q → 0 < roots q)
    (hKeep : ∀ q, q ∈ m → KeepRaw q)
    (hPres : LkDecodePreservesOn st st' roots KeepRaw) :
    UnivDeclStepTotalSafeBase.sfSafeExprMapInv st' d ∧ d.mem st' mp m := by
  have hP := hPres.mono hBag (fun q hq => hKeep q hq)
  refine ⟨UnivDeclStepTotalSafeBase.sfSafeExprMapInv_preserve hInv hP, ?_⟩
  unfold LkDecodeExprMapData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · simp only [h0, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h0, ↓reduceIte] at hm ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at hm
    | some sz =>
      simp only [htok] at hm ⊢
      have hEs : d.es ∈ m := v2b_map_mem_es h0 (by
        unfold LkDecodeExprMapData.mem; simp only [h0, ↓reduceIte, htok]; exact hm)
      exact ⟨hm.1, hm.2.1, hPres.2 d.es _ sz (hKeep d.es hEs) hm.2.2.1, hm.2.2.2⟩

private theorem v2b_exprPset_preserve {d : LkDecodeExprPsetData} {st st' : DecodeSt}
    {sp : BitVec 64} {m : Mem 64} {roots : Bag} {KeepRaw : BitVec 64 → Prop}
    (hInv : UnivDeclStepTotalSafeBase.sfSafeExprPsetInv st d) (hm : d.mem st sp m)
    (hBag : ∀ q, 0 < d.bag q → 0 < roots q)
    (hKeep : ∀ q, q ∈ m → KeepRaw q)
    (hPres : LkDecodePreservesOn st st' roots KeepRaw) :
    UnivDeclStepTotalSafeBase.sfSafeExprPsetInv st' d ∧ d.mem st' sp m := by
  have hP := hPres.mono hBag (fun q hq => hKeep q hq)
  refine ⟨UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_preserve hInv hP, ?_⟩
  unfold LkDecodeExprPsetData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · simp only [h0, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h0, ↓reduceIte] at hm ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at hm
    | some sz =>
      simp only [htok] at hm ⊢
      have hEs : d.es ∈ m := v2b_pset_mem_es h0 (by
        unfold LkDecodeExprPsetData.mem; simp only [h0, ↓reduceIte, htok]; exact hm)
      exact ⟨hm.1, hm.2.1, hPres.2 d.es _ sz (hKeep d.es hEs) hm.2.2.1, hm.2.2.2⟩

private theorem v2b_mvTc_preserve {td : LkDecodeTcStateData} {st st' : DecodeSt}
    {tcSt rt envPtr : BitVec 64} {mTc : Mem 64} {roots : Bag} {KeepRaw : BitVec 64 → Prop}
    (hMv : UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt envPtr td)
    (hmTc : td.mem st tcSt rt 0#64 envPtr mTc)
    (hBag : ∀ q, 0 < td.bag q → 0 < roots q)
    (hKeep : ∀ q, q ∈ mTc → KeepRaw q)
    (hPres : LkDecodePreservesOn st st' roots KeepRaw) :
    UnivSafeAddIndGlueBase.sfSafeMvTcInv st' tcSt envPtr td ∧
    td.mem st' tcSt rt 0#64 envPtr mTc := by
  have hUnp : ((cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) 0#64 ⋆ cell64 (tcSt + 16#64) envPtr ⋆
      lkNameGenMem (tcSt + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (tcSt + 208#64) td.envVer) ⋆
      (td.c0.mem st (tcSt + 40#64) ⋆ (td.c1.mem st (tcSt + 64#64) ⋆
       (td.c2.mem st (tcSt + 88#64) ⋆ (td.c3.mem st (tcSt + 112#64) ⋆
        (td.c4.mem st (tcSt + 136#64) ⋆ (td.s0.mem st (tcSt + 160#64) ⋆
         td.s1.mem st (tcSt + 184#64)))))))) mTc := by
    unfold LkDecodeTcStateData.mem at hmTc; fperm hmTc
  obtain ⟨mHdr, mCaches, hu0, hd0, hHdr, hCaches⟩ := sep_iff.mp hUnp
  obtain ⟨m0, mR1, hu1, hd1, hm0, hR1⟩ := sep_iff.mp hCaches
  obtain ⟨m1, mR2, hu2, hd2, hm1, hR2⟩ := sep_iff.mp hR1
  obtain ⟨m2, mR3, hu3, hd3, hm2, hR3⟩ := sep_iff.mp hR2
  obtain ⟨m3, mR4, hu4, hd4, hm3, hR4⟩ := sep_iff.mp hR3
  obtain ⟨m4, mR5, hu5, hd5, hm4, hR5⟩ := sep_iff.mp hR4
  obtain ⟨m5, m6, hu6, hd6, hm5, hm6⟩ := sep_iff.mp hR5
  have hSub0 : ∀ q, q ∈ m0 → KeepRaw q := fun q h =>
    hKeep q (v2b_mem_union_right hu0 (v2b_mem_union_left hu1 h))
  have hSub1 : ∀ q, q ∈ m1 → KeepRaw q := fun q h =>
    hKeep q (v2b_mem_union_right hu0 (v2b_mem_union_right hu1 (v2b_mem_union_left hu2 h)))
  have hSub2 : ∀ q, q ∈ m2 → KeepRaw q := fun q h =>
    hKeep q (v2b_mem_union_right hu0 (v2b_mem_union_right hu1
      (v2b_mem_union_right hu2 (v2b_mem_union_left hu3 h))))
  have hSub3 : ∀ q, q ∈ m3 → KeepRaw q := fun q h =>
    hKeep q (v2b_mem_union_right hu0 (v2b_mem_union_right hu1
      (v2b_mem_union_right hu2 (v2b_mem_union_right hu3 (v2b_mem_union_left hu4 h)))))
  have hSub4 : ∀ q, q ∈ m4 → KeepRaw q := fun q h =>
    hKeep q (v2b_mem_union_right hu0 (v2b_mem_union_right hu1
      (v2b_mem_union_right hu2 (v2b_mem_union_right hu3
        (v2b_mem_union_right hu4 (v2b_mem_union_left hu5 h))))))
  have hSub5 : ∀ q, q ∈ m5 → KeepRaw q := fun q h =>
    hKeep q (v2b_mem_union_right hu0 (v2b_mem_union_right hu1
      (v2b_mem_union_right hu2 (v2b_mem_union_right hu3
        (v2b_mem_union_right hu4 (v2b_mem_union_right hu5 (v2b_mem_union_left hu6 h)))))))
  have hSub6 : ∀ q, q ∈ m6 → KeepRaw q := fun q h =>
    hKeep q (v2b_mem_union_right hu0 (v2b_mem_union_right hu1
      (v2b_mem_union_right hu2 (v2b_mem_union_right hu3
        (v2b_mem_union_right hu4 (v2b_mem_union_right hu5 (v2b_mem_union_right hu6 h)))))))
  have hb : ∀ q, td.bag q = bagSingle td.ngPfx q + td.c0.bag q + td.c1.bag q + td.c2.bag q +
      td.c3.bag q + td.c4.bag q + td.s0.bag q + td.s1.bag q := fun q => by
    unfold LkDecodeTcStateData.bag; dsimp only [bagAdd]; omega
  obtain ⟨hc0', hm0'⟩ := v2b_exprMap_preserve hMv.2.2.2.2.1 hm0
    (fun q h => hBag q (by rw [hb]; omega)) hSub0 hPres
  obtain ⟨hc1', hm1'⟩ := v2b_exprMap_preserve hMv.2.2.2.2.2.1 hm1
    (fun q h => hBag q (by rw [hb]; omega)) hSub1 hPres
  obtain ⟨hc2', hm2'⟩ := v2b_exprMap_preserve hMv.2.2.2.2.2.2.1 hm2
    (fun q h => hBag q (by rw [hb]; omega)) hSub2 hPres
  obtain ⟨hc3', hm3'⟩ := v2b_exprMap_preserve hMv.2.2.2.2.2.2.2.1 hm3
    (fun q h => hBag q (by rw [hb]; omega)) hSub3 hPres
  obtain ⟨hc4', hm4'⟩ := v2b_exprMap_preserve hMv.2.2.2.2.2.2.2.2.1 hm4
    (fun q h => hBag q (by rw [hb]; omega)) hSub4 hPres
  obtain ⟨hp0', hm5'⟩ := v2b_exprPset_preserve hMv.2.2.2.2.2.2.2.2.2.1 hm5
    (fun q h => hBag q (by rw [hb]; omega)) hSub5 hPres
  obtain ⟨hp1', hm6'⟩ := v2b_exprPset_preserve hMv.2.2.2.2.2.2.2.2.2.2 hm6
    (fun q h => hBag q (by rw [hb]; omega)) hSub6 hPres
  obtain ⟨ngNm, hngD⟩ := hMv.2.2.1
  have hngD' : lkDecodeModel.denName st' td.ngPfx ngNm :=
    hPres.1 _ _ (hBag td.ngPfx (by rw [hb]; have := bagSingle_pos td.ngPfx; omega)) hngD
  have hmRep : ((cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) 0#64 ⋆ cell64 (tcSt + 16#64) envPtr ⋆
      lkNameGenMem (tcSt + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (tcSt + 208#64) td.envVer) ⋆
      (td.c0.mem st' (tcSt + 40#64) ⋆ (td.c1.mem st' (tcSt + 64#64) ⋆
       (td.c2.mem st' (tcSt + 88#64) ⋆ (td.c3.mem st' (tcSt + 112#64) ⋆
        (td.c4.mem st' (tcSt + 136#64) ⋆ (td.s0.mem st' (tcSt + 160#64) ⋆
         td.s1.mem st' (tcSt + 184#64)))))))) mTc :=
    sep_iff.mpr ⟨mHdr, mCaches, hu0, hd0, hHdr,
      sep_iff.mpr ⟨m0, mR1, hu1, hd1, hm0',
        sep_iff.mpr ⟨m1, mR2, hu2, hd2, hm1',
          sep_iff.mpr ⟨m2, mR3, hu3, hd3, hm2',
            sep_iff.mpr ⟨m3, mR4, hu4, hd4, hm3',
              sep_iff.mpr ⟨m4, mR5, hu5, hd5, hm4',
                sep_iff.mpr ⟨m5, m6, hu6, hd6, hm5', hm6'⟩⟩⟩⟩⟩⟩⟩
  refine ⟨⟨hMv.1, hMv.2.1, ⟨ngNm, hngD'⟩, hMv.2.2.2.1, hc0', hc1', hc2', hc3', hc4', hp0', hp1'⟩,
    ?_⟩
  unfold LkDecodeTcStateData.mem; fperm hmRep

private theorem v2b_preservesOn_of_heapLeOn {H H' : LkHeapMap} {raw : RawMap}
    {roots : Bag} (hle : LkHeapLeOn (HeapReach H (rcSupp roots)) H H') :
    LkDecodePreservesOn (H, raw) (H', raw) roots (fun _ => True) :=
  ⟨fun _ _ hpos hd =>
    lkDecodeDenNz_mono_on (st := (H, raw)) (st' := (H', raw)) hle
      (fun _ _ hq hstep => TwoZoneReach.step hq hstep) (TwoZoneReach.root hpos) hd,
   fun _ _ _ _ hl => hl⟩

private theorem v2b_bv_gt_64_iff (x : BitVec 64) :
    ((64#64 : BitVec 64).ult x = true) ↔ 64 < x.toNat := by
  simp [BitVec.ult]

private theorem v2b_bv_gt_128_iff (x : BitVec 64) :
    ((128#64 : BitVec 64).ult x = true) ↔ 128 < x.toNat := by
  simp [BitVec.ult]

/-! ## 1. V2 Spatial Predicates, Same-Core Env, Roots, & Cache-Buffer Raw Map -/

public section

/-- Exact 16-byte spatial layout of `LkSfV2AccelCtx`: `mctx` at `+0`, `nb_ctx` at `+8`. -/
@[expose] def lkSfV2AccelCtxMem (p mctx nbCtx : BitVec 64) : Mem 64 → Prop :=
  cell64 p mctx ⋆ cell64 (p + 8#64) nbCtx

/-- Two `LkDecodeEnvData` snapshots share the exact same environment table, slots, version, root
bag, and backing allocation token (differing at most in cached `qi`/`upGen` pins-cache fields). -/
@[expose] def SfV2EnvSameCore (e1 e2 : LkDecodeEnvData) : Prop :=
  e2.es = e1.es ∧ e2.cap = e1.cap ∧ e2.len = e1.len ∧ e2.tombs = e1.tombs ∧
  e2.tl = e1.tl ∧ e2.ver = e1.ver ∧ e2.slots = e1.slots ∧ e2.tokEs = e1.tokEs

theorem sfV2EnvSameCore_refl (e : LkDecodeEnvData) : SfV2EnvSameCore e e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sfV2EnvSameCore_trans {e1 e2 e3 : LkDecodeEnvData}
    (h12 : SfV2EnvSameCore e1 e2) (h23 : SfV2EnvSameCore e2 e3) : SfV2EnvSameCore e1 e3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.1.trans h12.2.2.2.2.2.1, h23.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.1,
   h23.2.2.2.2.2.2.2.trans h12.2.2.2.2.2.2.2⟩

theorem sfV2EnvSameCore_bag_eq {e1 e2 : LkDecodeEnvData}
    (h : SfV2EnvSameCore e1 e2) : e2.bag = e1.bag := by
  unfold LkDecodeEnvData.bag; rw [h.2.2.2.2.2.2.1]

/-- Root-bag membership covering ALL Mode-V heads, pin entries, AND NativeBin handles
(`sbaH`, `zbaH`, `u64H`, and every non-null `sing_heads[i]`). -/
@[expose] def SfV2RootsIn (rsl ev roH pm cw cs sbaH zbaH u64H : BitVec 64)
    (pes : List PinEntryTuple) (shWords : List (BitVec 64)) (roots : Bag) : Prop :=
  SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧
  0 < roots sbaH ∧ 0 < roots zbaH ∧ 0 < roots u64H ∧
  ∀ sh ∈ shWords, sh ≠ 0#64 → 0 < roots sh

theorem sfV2RootsIn_mono {rsl ev roH pm cw cs sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {shWords : List (BitVec 64)} {r1 r2 : Bag}
    (h : SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords r1)
    (hsub : ∀ q, 0 < r1 q → 0 < r2 q) :
    SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords r2 :=
  ⟨fun q hq => hsub q (h.1 q hq), hsub _ h.2.1, hsub _ h.2.2.1, hsub _ h.2.2.2.1,
   fun sh hmem hne => hsub sh (h.2.2.2.2 sh hmem hne)⟩

/-- Exact single-buffer `AllocMap` for a `LkDecodeExprMapData` hash-table slot array. -/
@[expose] def sfV2DecodeMapBufLive (d : LkDecodeExprMapData) : AllocMap :=
  if d.es = 0#64 then AllocMap.empty
  else match d.tokEs with
    | some sz => AllocMap.empty.insert d.es sz
    | none => AllocMap.empty

/-- Exact single-buffer `AllocMap` for a `LkDecodeExprPsetData` hash-table slot array. -/
@[expose] def sfV2DecodePsetBufLive (d : LkDecodeExprPsetData) : AllocMap :=
  if d.es = 0#64 then AllocMap.empty
  else match d.tokEs with
    | some sz => AllocMap.empty.insert d.es sz
    | none => AllocMap.empty

/-- Exact union `AllocMap` of all 7 cache hash-table buffers owned by `LkDecodeTcStateData`. -/
@[expose] def sfV2DecodeTcBufLive (td : LkDecodeTcStateData) : AllocMap :=
  allocMapUnion (sfV2DecodeMapBufLive td.c0)
    (allocMapUnion (sfV2DecodeMapBufLive td.c1)
      (allocMapUnion (sfV2DecodeMapBufLive td.c2)
        (allocMapUnion (sfV2DecodeMapBufLive td.c3)
          (allocMapUnion (sfV2DecodeMapBufLive td.c4)
            (allocMapUnion (sfV2DecodePsetBufLive td.s0)
              (sfV2DecodePsetBufLive td.s1))))))

theorem sfV2DecodeMapBufLive_extFramed (d : LkDecodeExprMapData) (st : DecodeSt) (mp : BitVec 64) :
    LkExtFramed (sfV2DecodeMapBufLive d) (d.mem st mp) := by
  intro q c hq m hm
  unfold sfV2DecodeMapBufLive at hq
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hq; cases hq
  · rw [ite_eq_right h0] at hq
    cases htok : d.tokEs with
    | none => rw [htok] at hq; cases hq
    | some sz =>
      rw [htok] at hq
      by_cases hqe : q = d.es
      · subst hqe; exact v2b_map_mem_es h0 hm
      · simp only [AllocMap.insert, AllocMap.empty, ite_eq_right hqe] at hq; cases hq

theorem sfV2DecodePsetBufLive_extFramed (d : LkDecodeExprPsetData) (st : DecodeSt)
    (sp : BitVec 64) :
    LkExtFramed (sfV2DecodePsetBufLive d) (d.mem st sp) := by
  intro q c hq m hm
  unfold sfV2DecodePsetBufLive at hq
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hq; cases hq
  · rw [ite_eq_right h0] at hq
    cases htok : d.tokEs with
    | none => rw [htok] at hq; cases hq
    | some sz =>
      rw [htok] at hq
      by_cases hqe : q = d.es
      · subst hqe; exact v2b_pset_mem_es h0 hm
      · simp only [AllocMap.insert, AllocMap.empty, ite_eq_right hqe] at hq; cases hq

/-- Every raw cache buffer in `sfV2DecodeTcBufLive td` is framed inside `td.mem`. -/
theorem sfV2DecodeTcBufLive_extFramed (td : LkDecodeTcStateData) (st : DecodeSt)
    (stPtr rt pool envPtr : BitVec 64) :
    LkExtFramed (sfV2DecodeTcBufLive td) (td.mem st stPtr rt pool envPtr) := by
  have hCaches : LkExtFramed (sfV2DecodeTcBufLive td)
      (td.c0.mem st (stPtr + 40#64) ⋆ (td.c1.mem st (stPtr + 64#64) ⋆
       (td.c2.mem st (stPtr + 88#64) ⋆ (td.c3.mem st (stPtr + 112#64) ⋆
        (td.c4.mem st (stPtr + 136#64) ⋆ (td.s0.mem st (stPtr + 160#64) ⋆
         td.s1.mem st (stPtr + 184#64))))))) :=
    v2b_allocMapUnion_extFramed (sfV2DecodeMapBufLive_extFramed td.c0 st _)
      (v2b_allocMapUnion_extFramed (sfV2DecodeMapBufLive_extFramed td.c1 st _)
        (v2b_allocMapUnion_extFramed (sfV2DecodeMapBufLive_extFramed td.c2 st _)
          (v2b_allocMapUnion_extFramed (sfV2DecodeMapBufLive_extFramed td.c3 st _)
            (v2b_allocMapUnion_extFramed (sfV2DecodeMapBufLive_extFramed td.c4 st _)
              (v2b_allocMapUnion_extFramed (sfV2DecodePsetBufLive_extFramed td.s0 st _)
                (sfV2DecodePsetBufLive_extFramed td.s1 st _))))))
  intro q c hq m hm
  have hm' : ((td.c0.mem st (stPtr + 40#64) ⋆ (td.c1.mem st (stPtr + 64#64) ⋆
      (td.c2.mem st (stPtr + 88#64) ⋆ (td.c3.mem st (stPtr + 112#64) ⋆
       (td.c4.mem st (stPtr + 136#64) ⋆ (td.s0.mem st (stPtr + 160#64) ⋆
        td.s1.mem st (stPtr + 184#64))))))) ⋆
      (cell64 stPtr rt ⋆ cell64 (stPtr + 8#64) pool ⋆ cell64 (stPtr + 16#64) envPtr ⋆
       lkNameGenMem (stPtr + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stPtr + 208#64) td.envVer)) m := by
    unfold LkDecodeTcStateData.mem at hm; fperm hm
  exact sep_mem_of_left hm' (hCaches q c hq)

/-! ## 2. Unified V2 Accelerator Context Invariant (`SfV2AccelCtxInv` & `SfV2AccelExtInv`) -/

/-- **Unified Option-B V2 Accelerator Context Invariant (`SfV2AccelCtxInv`):**
combines Mode-V (`LkSfModeVCtx` + `LkSfHookCfg` + `LkSfWpTrigger`), NativeBin (`LkSfNativeBinCtx` +
56-byte `LkSfNativeBinTrig` + `SfNativeBinTableMem` + `sing_heads`), shared Pass-1 Plain
`LkTcState` (`tcSt`), shared `univPinArrayMem` (`pins`), and 16-byte `LkSfV2AccelCtx` (`actx`),
matching `KernelV2.lean`'s concrete runtime layout byte-for-byte with ZERO new `structure`s! -/
@[expose] def SfV2AccelCtxInv (ro : RoState) (bins : List VerifiedNativeBin)
    (rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (shWords : List (BitVec 64))
    (roots : Bag) (st : DecodeSt) (hBag : Bag) (m : Mem 64) : Prop :=
  actx ≠ 0#64 ∧ tcSt ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ mvTrig ≠ 0#64 ∧
  mctx ≠ 0#64 ∧ nbTrig ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
  tbl ≠ 0#64 ∧ 1 ≤ bins.length ∧ bins.length ≤ 1024 ∧ singH ≠ 0#64 ∧
  shWords.length = bins.length ∧
  sbaH ≠ 0#64 ∧ zbaH ≠ 0#64 ∧ u64H ≠ 0#64 ∧ pExec ≠ 0#64 ∧
  ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM ∧
  (∃ headE : LkExpr, lkDecodeModel.den st u64H (.expr headE) ∧ lkDataIsGround headE.data = true) ∧
  (∃ sbaE : LkExpr, lkDecodeModel.den st sbaH (.expr sbaE)) ∧
  (∃ zbaE : LkExpr, lkDecodeModel.den st zbaH (.expr zbaE)) ∧
  (∀ sh ∈ shWords, sh ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den st sh (.expr shE)) ∧
  SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords roots ∧
  ∃ (mvTc : LkDecodeTcStateData) (mvEnv : BitVec 64)
    (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    hBag = mvTc.bag ∧
    UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt mvEnv mvTc ∧
    (mvTc.mem st tcSt rt 0#64 mvEnv ⋆
     lkSfHookCfgMem hkCfg rsl ev pins np ⋆
     lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
       sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem actx mctx nbCtx ⋆
     SfNativeBinTableMem ro bins tbl ⋆
     array64 singH shWords ⋆
     univPinArrayMem pins pes) m

/-- Frame-locality preservation of `SfV2AccelCtxInv` under any `LkDecodePreservesOn` preserving
`(bagAdd hBag roots)` and every raw address in `m`. -/
theorem sfV2AccelCtxInv_local {ro : RoState} {bins : List VerifiedNativeBin}
    {rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {roots hBag : Bag} {st st' : DecodeSt} {m : Mem 64}
    (hCtx : SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st hBag m)
    (hPres : LkDecodePreservesOn st st' (bagAdd hBag roots) (fun q => q ∈ m)) :
    SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' hBag m := by
  rcases hCtx with ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL,
    hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec, hDen, hU64D, hSbaD, hZbaD,
    hShD, hRoots, mvTc, mvEnv, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq, hMvInv, hm⟩
  have hPresR : LkDecodePreservesOn st st' roots (fun q => q ∈ m) :=
    hPres.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)
  have hDen' : ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM :=
    modeVBlobDen_preserve_of_den hDen (fun q v hq hd' => hPresR.1 q v hq hd') hRoots.1
  obtain ⟨headE, hHeadD, hHeadG⟩ := hU64D
  obtain ⟨sbaE, hSbaE⟩ := hSbaD
  obtain ⟨zbaE, hZbaE⟩ := hZbaD
  have hU64D' : ∃ headE : LkExpr,
      lkDecodeModel.den st' u64H (.expr headE) ∧ lkDataIsGround headE.data = true :=
    ⟨headE, hPresR.1 _ _ hRoots.2.2.2.1 hHeadD, hHeadG⟩
  have hSbaD' : ∃ sbaE : LkExpr, lkDecodeModel.den st' sbaH (.expr sbaE) :=
    ⟨sbaE, hPresR.1 _ _ hRoots.2.1 hSbaE⟩
  have hZbaD' : ∃ zbaE : LkExpr, lkDecodeModel.den st' zbaH (.expr zbaE) :=
    ⟨zbaE, hPresR.1 _ _ hRoots.2.2.1 hZbaE⟩
  have hShD' : ∀ sh ∈ shWords, sh ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den st' sh (.expr shE) :=
    fun sh hmem hne =>
      let ⟨shE, hshE⟩ := hShD sh hmem hne
      ⟨shE, hPresR.1 _ _ (hRoots.2.2.2.2 sh hmem hne) hshE⟩
  obtain ⟨mTc, mRest, huTc, hdTc, hmTc, hmRest⟩ := sep_iff.mp (by fperm hm :
    (mvTc.mem st tcSt rt 0#64 mvEnv ⋆ _) m)
  obtain ⟨hMvInv', hmTc'⟩ := v2b_mvTc_preserve hMvInv hmTc
    (fun q hq => bagAdd_pos_left (hBagEq ▸ hq))
    (fun q hq => v2b_mem_union_left huTc hq) hPres
  have hm' := sep_iff.mpr ⟨mTc, mRest, huTc, hdTc, hmTc', hmRest⟩
  exact ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL,
    hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec, hDen', hU64D', hSbaD', hZbaD',
    hShD', hRoots, mvTc, mvEnv, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq, hMvInv',
    by fperm hm'⟩

/-- Base-address membership inside `SfV2AccelCtxInv` (`tcSt`, `actx`, `mctx`, `nbCtx`, `pins`). -/
theorem sfV2AccelCtxInv_mem_base {ro : RoState} {bins : List VerifiedNativeBin}
    {rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {roots hBag : Bag} {st : DecodeSt} {m : Mem 64}
    (hCtx : SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st hBag m) :
    tcSt ∈ m ∧ actx ∈ m ∧ mctx ∈ m ∧ nbCtx ∈ m ∧ pins ∈ m := by
  rcases hCtx with ⟨_, _, _, _, _, _, _, _, hNp1, _, hPesL, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, mvTc, mvEnv, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, _, _, hm⟩
  have hTc : tcSt ∈ m := sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hm; fperm hm :
    (cell64 tcSt rt ⋆ _) m) fun _ => cell64_mem_base
  have hAc : actx ∈ m := sep_mem_of_left (by unfold lkSfV2AccelCtxMem at hm; fperm hm :
    (cell64 actx mctx ⋆ _) m) fun _ => cell64_mem_base
  have hMc : mctx ∈ m := sep_mem_of_left (by unfold lkSfModeVCtxMem at hm; fperm hm :
    (cell64 mctx tcSt ⋆ _) m) fun _ => cell64_mem_base
  have hNc : nbCtx ∈ m := sep_mem_of_left (by unfold lkSfNativeBinCtxMem at hm; fperm hm :
    (cell64 nbCtx tcSt ⋆ _) m) fun _ => cell64_mem_base
  have hPn : pins ∈ m := by
    cases hpes : pes with
    | nil => rw [hpes] at hPesL; simp at hPesL; omega
    | cons p0 ps =>
      rw [hpes] at hm
      exact sep_mem_of_left (by unfold univPinArrayMem univPinEntryMem at hm; fperm hm :
        (cell64 pins p0.1 ⋆ _) m) fun _ => cell64_mem_base
  exact ⟨hTc, hAc, hMc, hNc, hPn⟩

/-- **Pinned-Hook V2 External Resource Invariant (`SfV2AccelExtInv`):**
exact `extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop` shape matching
`sfMpzBoundLe_budgetApi_7entries_rawExt`, owning pinned
`lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆ SfV2AccelCtxInv ... ⋆ F_outer`,
carrying `R_ext = bagAdd hBag rest` and `A_ext = allocMapUnion (sfV2DecodeTcBufLive mvTc) rawOuter`!
-/
@[expose] def SfV2AccelExtInv (ro : RoState) (bins : List VerifiedNativeBin)
    (rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (shWords : List (BitVec 64))
    (rest : Bag) (rawOuter : AllocMap) (F_outer : Mem 64 → Prop)
    (H : LkHeapMap) (R_ext : BitVec 64 → Nat) (A_ext : AllocMap) (m : Mem 64) : Prop :=
  LkExtFramed rawOuter F_outer ∧
  ∃ (rawSt : RawMap) (hBag : Bag) (hits misses rej : BitVec 64)
    (mvTc : LkDecodeTcStateData) (mvEnv : BitVec 64)
    (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    let st : DecodeSt := (H, rawSt)
    R_ext = bagAdd hBag rest ∧
    A_ext = allocMapUnion (sfV2DecodeTcBufLive mvTc) rawOuter ∧
    hBag = mvTc.bag ∧
    actx ≠ 0#64 ∧ tcSt ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ mvTrig ≠ 0#64 ∧
    mctx ≠ 0#64 ∧ nbTrig ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
    pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
    tbl ≠ 0#64 ∧ 1 ≤ bins.length ∧ bins.length ≤ 1024 ∧ singH ≠ 0#64 ∧
    shWords.length = bins.length ∧
    sbaH ≠ 0#64 ∧ zbaH ≠ 0#64 ∧ u64H ≠ 0#64 ∧ pExec ≠ 0#64 ∧
    ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM ∧
    (∃ headE : LkExpr,
      lkDecodeModel.den st u64H (.expr headE) ∧ lkDataIsGround headE.data = true) ∧
    (∃ sbaE : LkExpr, lkDecodeModel.den st sbaH (.expr sbaE)) ∧
    (∃ zbaE : LkExpr, lkDecodeModel.den st zbaH (.expr zbaE)) ∧
    (∀ sh ∈ shWords, sh ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den st sh (.expr shE)) ∧
    SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords rest ∧
    UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt mvEnv mvTc ∧
    (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
     mvTc.mem st tcSt rt 0#64 mvEnv ⋆
     lkSfHookCfgMem hkCfg rsl ev pins np ⋆
     lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
       sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem actx mctx nbCtx ⋆
     SfNativeBinTableMem ro bins tbl ⋆
     array64 singH shWords ⋆
     univPinArrayMem pins pes ⋆
     F_outer) m

/-- Monotonicity (`extMono`) of `SfV2AccelExtInv` under ANY `LkHeapLeOn (HeapReach H (rcSupp
R_ext)) H H'`! -/
theorem sfV2AccelExtInv_mono {ro : RoState} {bins : List VerifiedNativeBin}
    {rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H H' : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {m : Mem 64}
    (hExt : SfV2AccelExtInv ro bins rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords rest rawOuter
      F_outer H R_ext A_ext m)
    (hle : LkHeapLeOn (HeapReach H (rcSupp R_ext)) H H') :
    SfV2AccelExtInv ro bins rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords rest rawOuter
      F_outer H' R_ext A_ext m := by
  rcases hExt with ⟨hFrO, rawSt, hBag, hits, misses, rej, mvTc, mvEnv,
    t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hBagEq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec,
    hDen, hU64D, hSbaD, hZbaD, hShD, hRoots, hMvInv, hm⟩
  have hPres : LkDecodePreservesOn (H, rawSt) (H', rawSt) (bagAdd hBag rest) (fun _ => True) :=
    v2b_preservesOn_of_heapLeOn (hReq ▸ hle)
  have hPresR : LkDecodePreservesOn (H, rawSt) (H', rawSt) rest (fun _ => True) :=
    hPres.mono (fun _ h => bagAdd_pos_right h) (fun _ _ => trivial)
  have hDen' := modeVBlobDen_preserve_of_den hDen (fun q v hq hd' => hPresR.1 q v hq hd') hRoots.1
  obtain ⟨headE, hHeadD, hHeadG⟩ := hU64D
  obtain ⟨sbaE, hSbaE⟩ := hSbaD
  obtain ⟨zbaE, hZbaE⟩ := hZbaD
  have hU64D' : ∃ headE : LkExpr,
      lkDecodeModel.den (H', rawSt) u64H (.expr headE) ∧ lkDataIsGround headE.data = true :=
    ⟨headE, hPresR.1 _ _ hRoots.2.2.2.1 hHeadD, hHeadG⟩
  have hSbaD' : ∃ sbaE : LkExpr, lkDecodeModel.den (H', rawSt) sbaH (.expr sbaE) :=
    ⟨sbaE, hPresR.1 _ _ hRoots.2.1 hSbaE⟩
  have hZbaD' : ∃ zbaE : LkExpr, lkDecodeModel.den (H', rawSt) zbaH (.expr zbaE) :=
    ⟨zbaE, hPresR.1 _ _ hRoots.2.2.1 hZbaE⟩
  have hShD' : ∀ sh ∈ shWords, sh ≠ 0#64 →
      ∃ shE : LkExpr, lkDecodeModel.den (H', rawSt) sh (.expr shE) := fun sh hmem hne =>
    let ⟨shE, hshE⟩ := hShD sh hmem hne
    ⟨shE, hPresR.1 _ _ (hRoots.2.2.2.2 sh hmem hne) hshE⟩
  obtain ⟨mTc, mRest, huTc, hdTc, hmTc, hmRest⟩ := sep_iff.mp (by fperm hm :
    (mvTc.mem (H, rawSt) tcSt rt 0#64 mvEnv ⋆ _) m)
  obtain ⟨hMvInv', hmTc'⟩ := v2b_mvTc_preserve hMvInv hmTc
    (fun q hq => bagAdd_pos_left (hBagEq ▸ hq)) (fun _ _ => trivial) hPres
  have hm' := sep_iff.mpr ⟨mTc, mRest, huTc, hdTc, hmTc', hmRest⟩
  exact ⟨hFrO, rawSt, hBag, hits, misses, rej, mvTc, mvEnv,
    t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hBagEq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec,
    hDen', hU64D', hSbaD', hZbaD', hShD', hRoots, hMvInv', by fperm hm'⟩

/-- Raw-buffer framing (`extFramed`) of `SfV2AccelExtInv`: EVERY address in `A_ext` is mapped in
`m` (`LkExtFramed A_ext (Eq m)`), directly matching `sfMpzBoundLe_budgetApi_7entries_rawExt`! -/
theorem sfV2AccelExtInv_framed {ro : RoState} {bins : List VerifiedNativeBin}
    {rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {m : Mem 64}
    (hExt : SfV2AccelExtInv ro bins rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords rest rawOuter
      F_outer H R_ext A_ext m) :
    LkExtFramed A_ext (Eq m) := by
  rcases hExt with ⟨hFrO, rawSt, _, _, _, _, mvTc, mvEnv,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hAeq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hm⟩
  subst hAeq
  intro q c hq m' hmEq
  subst hmEq
  have hPair : LkExtFramed (allocMapUnion (sfV2DecodeTcBufLive mvTc) rawOuter)
      (mvTc.mem (H, rawSt) tcSt rt 0#64 mvEnv ⋆ F_outer) :=
    v2b_allocMapUnion_extFramed (sfV2DecodeTcBufLive_extFramed mvTc (H, rawSt) tcSt rt 0#64 mvEnv)
      hFrO
  exact sep_mem_of_left (by fperm hm :
    ((mvTc.mem (H, rawSt) tcSt rt 0#64 mvEnv ⋆ F_outer) ⋆ _) m) (hPair q c hq)

/-! ## 3. Parametric V2 JIT / CoreVM Executor Contract (`SfV2JitExecSafe`) -/

/-- **Heap Monotonicity for Pure-Nat Executors (`SfV2NewMpzOnly`):**
every live heap object in `H'` either existed in `H` with identical payload (preserving all
non-MPZ payloads and Expr tags) or is a freshly allocated strictly bounded MPZ
(`< lkMaxMpzLimbs`). Satisfied by both `lk_sf_corevm_exec_cb` and any verified `JitWpX64`
executor! -/
@[expose] def SfV2NewMpzOnly (H H' : LkHeapMap) : Prop :=
  ∀ p o, H' p = some o →
    (∃ o0, H p = some o0 ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.csSz = o0.hdr.csSz ∧
      o.hdr.other = o0.hdr.other ∧ o.pay = o0.pay) ∨
    (H p = none ∧ ∃ a s d ls lc, o.pay = .mpz a s d ls lc ∧ ls.length < lkMaxMpzLimbs)

/-- **Parametric Total-Safety Contract for `mctx->jit_exec_fn` (`SfV2JitExecSafe`):**
plain `Prop` definition (`0` new `structure`s!) capturing BOTH `lk_sf_corevm_exec_cb` AND any
verified `JitWpX64`-backed native executor at `pExec` in `Ψ`, preserving full
`LkDecodePreservesReach` (`MsStep`-compatible) and `SfV2NewMpzOnly`! -/
@[expose] def SfV2JitExecSafe (Ψ : CodeSpecEnv) (pExec rt : BitVec 64) : Prop :=
  ∀ (progNat inbufNat scrLen outRc outBuf : BitVec 64)
    (nProg nIn : Nat) (st : DecodeSt) (roots : Bag) (F : Mem 64 → Prop)
    (m : Mem 64) (Q : Post [i32]),
    rt ≠ 0#64 → outRc ≠ 0#64 → outBuf ≠ 0#64 →
    LkExtFramed st.2 F →
    lkDecodeModel.den st progNat (.nat nProg) →
    lkDecodeModel.den st inbufNat (.nat nIn) →
    (lkDecodeModel.inv rt st roots ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m →
    (∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' roots (fun _ => True) →
      SfV2NewMpzOnly st.1 st'.1 →
      (rcN = 0#64 ∨ ∃ nR : Nat, lkDecodeModel.den st' rcN (.nat nR)) →
      (bufN = 0#64 ∨ ∃ nB : Nat, lkDecodeModel.den st' bufN (.nat nB)) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
            (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) roots))) ⋆
       cell64 outRc rcN ⋆ cell64 outBuf bufN ⋆ F) m' →
      Q (ret, ()) m') →
    Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
      (rt, progNat, inbufNat, scrLen, outRc, outBuf, ()) m Q (fun _ _ _ _ => False)

/-! ## 4. Core V2 `SimpleInductV2` Helper WPs (`tc_err_to_ad_err`, `sync_ctx_env`, `alloc`,
`free`) -/

/-- Exact Option-B `max_rec_depth` clamp (`[1, 64]`): maps `0` or `> 64` to `64#64`. -/
@[expose] def lkSfV2ClampMrd (mrd : BitVec 64) : BitVec 64 :=
  if mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true then 64#64 else mrd

/-- Exact Option-B `fuel` clamp (`[1, 128]`): maps `0` or `> 128` to `128#64`. -/
@[expose] def lkSfV2ClampFuel (fl : BitVec 64) : BitVec 64 :=
  if fl = 0#64 ∨ (128#64 : BitVec 64).ult fl = true then 128#64 else fl

theorem lkSfV2ClampMrd_bounds (mrd : BitVec 64) :
    1 ≤ (lkSfV2ClampMrd mrd).toNat ∧ (lkSfV2ClampMrd mrd).toNat ≤ 64 := by
  unfold lkSfV2ClampMrd
  by_cases h : mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]
    have h0 : mrd ≠ 0#64 := fun heq => h (Or.inl heq)
    have hle : ¬ 64 < mrd.toNat := fun hgt => h (Or.inr ((v2b_bv_gt_64_iff mrd).mpr hgt))
    have hpos : mrd.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega

theorem lkSfV2ClampFuel_bounds (fl : BitVec 64) :
    1 ≤ (lkSfV2ClampFuel fl).toNat ∧ (lkSfV2ClampFuel fl).toNat ≤ 128 := by
  unfold lkSfV2ClampFuel
  by_cases h : fl = 0#64 ∨ (128#64 : BitVec 64).ult fl = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]
    have h0 : fl ≠ 0#64 := fun heq => h (Or.inl heq)
    have hle : ¬ 128 < fl.toNat := fun hgt => h (Or.inr ((v2b_bv_gt_128_iff fl).mpr hgt))
    have hpos : fl.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega

theorem lk_sf_v2_tc_err_to_ad_err_wp (Γ : Env) :
    ∀ xs m Q X, lkSfTcErrToAdErrSpec xs m Q X →
      Func.wp Γ lk_sf_v2_tc_err_to_ad_err.body xs m Q X := by
  dsimp [lk_sf_v2_tc_err_to_ad_err]
  rintro ⟨tcErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_tc_err_to_ad_err_body
  dsimp only [lkSfTcErrToAdErrSpec, lkSfTcErrToAdErr] at h
  by_cases h13 : tcErr.ule 13#32 = true
  · rw [ite_eq_left h13] at h; sym => fsteps
  · rw [ite_eq_right h13] at h
    have h13f : tcErr.ule 13#32 = false := Bool.eq_false_iff.mpr h13
    by_cases h14 : tcErr = 14#32
    · rw [ite_eq_left h14] at h; subst h14; sym => fsteps
    · rw [ite_eq_right h14] at h
      by_cases h15 : tcErr = 15#32
      · rw [ite_eq_left h15] at h; subst h15; sym => fsteps
      · rw [ite_eq_right h15] at h
        by_cases h16 : tcErr = 16#32
        · rw [ite_eq_left h16] at h; subst h16; sym => fsteps
        · rw [ite_eq_right h16] at h
          by_cases h17 : tcErr = 17#32
          · rw [ite_eq_left h17] at h; subst h17; sym => fsteps
          · rw [ite_eq_right h17] at h; sym => fsteps

theorem lk_sf_v2_sync_ctx_env_wp (Γ : Env) {S_clr : Spec [i64] []} (hM : SpecMono S_clr)
    (hClr : Γ.Has "lk_tc_state_clear_caches" S_clr) :
    ∀ xs m Q X, lkSfSyncCtxEnvSpec S_clr xs m Q X →
      Func.wp Γ lk_sf_v2_sync_ctx_env.body xs m Q X := by
  dsimp [lk_sf_v2_sync_ctx_env]; rintro ⟨st, env, ⟨⟩⟩ m Q X ⟨ce, cv, ev, R0, hm0, hbr⟩
  unfold Func.wp lk_sf_v2_sync_ctx_env_body; dsimp only at hbr
  by_cases he0 : env = 0#64
  · subst he0
    simp only [↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ 0#64
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hce0 : ce = 0#64 := Classical.not_not.mp hne; subst hce0
      by_cases hv : cv ≠ 0#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hcv0 : cv = 0#64 := Classical.not_not.mp hv; subst hcv0; sym => fsteps
  · simp only [he0, ↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ env
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hceq : ce = env := Classical.not_not.mp hne; subst ce
      by_cases hv : cv ≠ ev ^^^ env * 0x9E3779B97F4A7C15#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hveq : cv = ev ^^^ env * 0x9E3779B97F4A7C15#64 := Classical.not_not.mp hv
        subst hveq; sym => fsteps

/-- CPS spec for `lk_sf_v2_alloc_tc(ctx, env, lctx, safety)` enforcing explicit `(64, 128)` budget
clamping via `lkSfV2ClampMrd` and `lkSfV2ClampFuel`. -/
@[expose] def lkSfV2AllocTcSpec (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_init : Spec [i64, i64, i32, i64, i64, i64] []) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (ctx, env, lctx, safety, ()) m Q _ =>
    if ctx = 0#64 then Q (0#64, ()) m
    else ∃ (st : BitVec 64) (R0 : Mem 64 → Prop), (cell64 ctx st ⋆ R0) m ∧
      if st = 0#64 then Q (0#64, ()) m
      else lkCps S_sync (st, env, ()) (fun () m1 =>
        ∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        lkCps S_mal (rt, 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then Q (0#64, ()) m2
          else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
             cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
            lkCps S_init (raw, st, safety, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fuel, hooks, ())
              (fun () m3 =>
              if lctx = 0#64 then Q (raw, ()) m3
              else ∃ (lh : BitVec 64) (R3 : Mem 64 → Prop), (cell64 lctx lh ⋆ R3) m3 ∧
                lkCps lkIncSpec (lh, ()) (fun () m4 =>
                  ∃ (lh2 ln2 lp2 oh on op : BitVec 64) (R4 : Mem 64 → Prop),
                    (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆ cell64 (lctx + 16#64) lp2 ⋆
                     cell64 (raw + 8#64) oh ⋆ cell64 (raw + 16#64) on ⋆
                     cell64 (raw + 24#64) op ⋆ R4) m4 ∧
                    ∀ m5, (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆
                           cell64 (lctx + 16#64) lp2 ⋆ cell64 (raw + 8#64) lh2 ⋆
                           cell64 (raw + 16#64) ln2 ⋆ cell64 (raw + 24#64) lp2 ⋆ R4) m5 →
                      Q (raw, ()) m5) m3) m2) m1) m

theorem lkSfV2AllocTcSpec_mono {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSy : SpecMono S_sync) (hMa : SpecMono S_mal) (hIn : SpecMono S_init) :
    SpecMono (lkSfV2AllocTcSpec S_sync S_mal S_init) := by
  rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2AllocTcSpec] at h ⊢
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hc] at h ⊢; rcases h with ⟨st, R0, hm0, hbr⟩
    refine ⟨st, R0, hm0, ?_⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hs] at hbr ⊢
      refine lkCps_mono hSy hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ⟨rt, R1, hm1, ?_⟩
      refine lkCps_mono hMa hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hr] at h2 ⊢; rcases h2 with ⟨hk, mrd, fl, R2, hm2, hin⟩
        refine ⟨hk, mrd, fl, R2, hm2, lkCps_mono hIn hin fun () m3 h3 => ?_⟩
        by_cases hl : lctx = 0#64
        · rw [ite_eq_left hl] at h3 ⊢; exact himp _ _ h3
        · rw [ite_eq_right hl] at h3 ⊢; rcases h3 with ⟨lh, R3, hm3, hinc⟩
          exact ⟨lh, R3, hm3, lkCps_mono TypeChecker.EngineWpState.lkIncSpec_mono hinc
            fun () m4 ⟨a, b, c, d, e, f, R4, hm4, hkQ⟩ =>
              ⟨a, b, c, d, e, f, R4, hm4, fun m5 hm5 => himp _ _ (hkQ m5 hm5)⟩⟩

theorem lk_sf_v2_alloc_tc_wp (Γ : Env)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkSfV2AllocTcSpec S_sync S_mal S_init xs m Q X →
      Func.wp Γ lk_sf_v2_alloc_tc.body xs m Q X := by
  dsimp [lk_sf_v2_alloc_tc]; rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_alloc_tc_body; dsimp only [lkSfV2AllocTcSpec] at h
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  · rw [ite_eq_right hc] at h; rcases h with ⟨st, R0, hm0, hbr⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr; subst hs; sym => fsteps
    · rw [ite_eq_right hs] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hSync hSyM hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ?_
        sym => fsteps; ftactic =>
          refine wp_call_m hMal hMaM hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
          by_cases hr : raw = 0#64
          · rw [ite_eq_left hr] at h2; subst hr; sym => fsteps
          · rw [ite_eq_right hr] at h2; rcases h2 with ⟨hk, mrd, fl, R2, hm2, hin⟩
            by_cases hm0 : mrd = 0#64
            · subst hm0
              by_cases hf0 : fl = 0#64
              · subst hf0
                simp only [lkSfV2ClampMrd, lkSfV2ClampFuel, true_or, ↓reduceIte] at hin
                sym => fsteps; ftactic =>
                  refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                  by_cases hl : lctx = 0#64
                  · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                  · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                    sym => fsteps; ftactic =>
                      refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                        fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                      sym => fsteps; ftactic => framecalc
              · by_cases hfgt : (128#64 : BitVec 64).ult fl = true
                · simp only [lkSfV2ClampMrd, lkSfV2ClampFuel, true_or, hfgt, or_true, ↓reduceIte]
                    at hin
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                    by_cases hl : lctx = 0#64
                    · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                    · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                      sym => fsteps; ftactic =>
                        refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                          fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                        sym => fsteps; ftactic => framecalc
                · have hfgf : (128#64 : BitVec 64).ult fl = false := Bool.eq_false_iff.mpr hfgt
                  have hcm : lkSfV2ClampMrd 0#64 = 64#64 := by
                    simp [lkSfV2ClampMrd]
                  have hcf : lkSfV2ClampFuel fl = fl := by
                    unfold lkSfV2ClampFuel
                    rw [ite_eq_right (by rintro (h | h); exact hf0 h; exact hfgt h)]
                  rw [hcm, hcf] at hin
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                    by_cases hl : lctx = 0#64
                    · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                    · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                      sym => fsteps; ftactic =>
                        refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                          fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                        sym => fsteps; ftactic => framecalc
            · by_cases hmgt : (64#64 : BitVec 64).ult mrd = true
              · have hcm : lkSfV2ClampMrd mrd = 64#64 := by
                  unfold lkSfV2ClampMrd; rw [ite_eq_left (Or.inr hmgt)]
                by_cases hf0 : fl = 0#64
                · subst hf0
                  have hcf : lkSfV2ClampFuel 0#64 = 128#64 := by simp [lkSfV2ClampFuel]
                  rw [hcm, hcf] at hin
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                    by_cases hl : lctx = 0#64
                    · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                    · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                      sym => fsteps; ftactic =>
                        refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                          fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                        sym => fsteps; ftactic => framecalc
                · by_cases hfgt : (128#64 : BitVec 64).ult fl = true
                  · have hcf : lkSfV2ClampFuel fl = 128#64 := by
                      unfold lkSfV2ClampFuel; rw [ite_eq_left (Or.inr hfgt)]
                    rw [hcm, hcf] at hin
                    sym => fsteps; ftactic =>
                      refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                      by_cases hl : lctx = 0#64
                      · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                      · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                        sym => fsteps; ftactic =>
                          refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                            fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                          sym => fsteps; ftactic => framecalc
                  · have hfgf : (128#64 : BitVec 64).ult fl = false := Bool.eq_false_iff.mpr hfgt
                    have hcf : lkSfV2ClampFuel fl = fl := by
                      unfold lkSfV2ClampFuel
                      rw [ite_eq_right (by rintro (h | h); exact hf0 h; exact hfgt h)]
                    rw [hcm, hcf] at hin
                    sym => fsteps; ftactic =>
                      refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                      by_cases hl : lctx = 0#64
                      · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                      · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                        sym => fsteps; ftactic =>
                          refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                            fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                          sym => fsteps; ftactic => framecalc
              · have hmgf : (64#64 : BitVec 64).ult mrd = false := Bool.eq_false_iff.mpr hmgt
                have hcm : lkSfV2ClampMrd mrd = mrd := by
                  unfold lkSfV2ClampMrd
                  rw [ite_eq_right (by rintro (h | h); exact hm0 h; exact hmgt h)]
                by_cases hf0 : fl = 0#64
                · subst hf0
                  have hcf : lkSfV2ClampFuel 0#64 = 128#64 := by simp [lkSfV2ClampFuel]
                  rw [hcm, hcf] at hin
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                    by_cases hl : lctx = 0#64
                    · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                    · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                      sym => fsteps; ftactic =>
                        refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                          fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                        sym => fsteps; ftactic => framecalc
                · by_cases hfgt : (128#64 : BitVec 64).ult fl = true
                  · have hcf : lkSfV2ClampFuel fl = 128#64 := by
                      unfold lkSfV2ClampFuel; rw [ite_eq_left (Or.inr hfgt)]
                    rw [hcm, hcf] at hin
                    sym => fsteps; ftactic =>
                      refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                      by_cases hl : lctx = 0#64
                      · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                      · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                        sym => fsteps; ftactic =>
                          refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                            fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                          sym => fsteps; ftactic => framecalc
                  · have hfgf : (128#64 : BitVec 64).ult fl = false := Bool.eq_false_iff.mpr hfgt
                    have hcf : lkSfV2ClampFuel fl = fl := by
                      unfold lkSfV2ClampFuel
                      rw [ite_eq_right (by rintro (h | h); exact hf0 h; exact hfgt h)]
                    rw [hcm, hcf] at hin
                    sym => fsteps; ftactic =>
                      refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                      by_cases hl : lctx = 0#64
                      · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                      · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                        sym => fsteps; ftactic =>
                          refine wp_call_m hInc TypeChecker.EngineWpState.lkIncSpec_mono hinc
                            fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                          sym => fsteps; ftactic => framecalc

theorem lk_sf_v2_free_tc_wp (Γ : Env) {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free)
    (hDest : Γ.Has "lk_tc_destroy" S_dest) (hFree : Γ.Has "c0_mheap_free" S_free) :
    ∀ xs m Q X, lkSfFreeTcSpec S_dest S_free xs m Q X →
      Func.wp Γ lk_sf_v2_free_tc.body xs m Q X := by
  dsimp [lk_sf_v2_free_tc]; rintro ⟨tc, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_free_tc_body; dsimp only [lkSfFreeTcSpec] at h
  by_cases h0 : tc = 0#64
  · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at h; rcases h with ⟨st, rt, R, hm, hd⟩
    sym => fsteps; ftactic =>
      refine wp_call_m hDest hDM hd fun () m1 hf => ?_
      exact wp_call_m hFree hFM hf fun () _ hq => hq

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2AccelCtxMem
#assert_std3 SfV2EnvSameCore
#assert_std3 sfV2EnvSameCore_refl
#assert_std3 sfV2EnvSameCore_trans
#assert_std3 sfV2EnvSameCore_bag_eq
#assert_std3 SfV2RootsIn
#assert_std3 sfV2RootsIn_mono
#assert_std3 sfV2DecodeMapBufLive
#assert_std3 sfV2DecodePsetBufLive
#assert_std3 sfV2DecodeTcBufLive
#assert_std3 sfV2DecodeMapBufLive_extFramed
#assert_std3 sfV2DecodePsetBufLive_extFramed
#assert_std3 sfV2DecodeTcBufLive_extFramed
#assert_std3 SfV2AccelCtxInv
#assert_std3 sfV2AccelCtxInv_local
#assert_std3 sfV2AccelCtxInv_mem_base
#assert_std3 SfV2AccelExtInv
#assert_std3 sfV2AccelExtInv_mono
#assert_std3 sfV2AccelExtInv_framed
#assert_std3 SfV2NewMpzOnly
#assert_std3 SfV2JitExecSafe
#assert_std3 lkSfV2ClampMrd
#assert_std3 lkSfV2ClampFuel
#assert_std3 lkSfV2ClampMrd_bounds
#assert_std3 lkSfV2ClampFuel_bounds
#assert_std3 lk_sf_v2_tc_err_to_ad_err_wp
#assert_std3 lk_sf_v2_sync_ctx_env_wp
#assert_std3 lkSfV2AllocTcSpec
#assert_std3 lkSfV2AllocTcSpec_mono
#assert_std3 lk_sf_v2_alloc_tc_wp
#assert_std3 lk_sf_v2_free_tc_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase
