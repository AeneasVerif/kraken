/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Spatial Bridges, Formal Obstructions, & Real Compiled Callback Specs (`UnivCbBridgeWpOps`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on all public declarations, `0` `sorry`) Wave-E3 core bridge module:

1. **Concrete `sfCbExtFrame` / `sfCbStaticExtFrame` / `sfCbKeepMeta` & Spatial Bridges:**
   - `CodeSpecConj` (conjunctive code-spec property combining `hSpec : Ψ ... Q` with compiled
     soundness via `CodeSpec.Conforms`),
   - Concrete `sfCbExtFrame` (dynamic-`tc` `LkSfCtx` + `LkTcState` + `lkNameGenMem` + `SfTcCaches`
     + `HooksMem`) and `sfCbStaticExtFrame` (pre-allocated static `tc` for verbatim
     `SfAssemblyCallbackBridgeH`), with unconditional `KeepMetaOnFrame` for `sfCbKeepMeta`,
   - Exact spatial bridge `SfEnvLiveCoreAt` ↔ `LkTwoZoneExtInv ⋆ lkEnvLiveMemVerCov`, plus
     `cvalHeapOf` / `denExpr` / `denVExpr` preservation under `BorrowStepH`!
2. **Formal `0`-Hypothesis Obstruction Theorems (Honest Obstruction Rule):**
   - `obstruct_lkTcInit_lparams_zero_not_sfAssemblyInvH`: `tc + 40#64 = 0#64` (written by
     `lk_tc_init`) is mathematically incompatible with `SfAssemblyInvH`,
   - `obstruct_checkLevel_lp0_not_tcLowerCicInvH`: real compiled `lk_tc_check_level` returns `1#32`
     when `tc->lparams == 0`, refuting `TcLowerCicInvH.checkLevel_ok` on `Level.param`,
   - `obstruct_sfAssemblyCallbackBridgeH_vs_real_ad_check`: exhibits the separating predicate
     `P := fun _ _ m' => ∃ R, (cell (t := i32) errPtr 42#32 ⋆ R) m'` that holds at any pre-state
     with `*errPtr = 42#32` (preserved across disjoint `lk_tc_check`) yet fails at any post-state
     with `*errPtr = 0#32` (as written by real compiled `lk_sf_ad_check`)!
3. **Real Compiled C0 Dynamic-`tc` Callback Execution Lemmas (`sfCbFullEnv ro Ψ Γalg`):**
   - `SfDiagDropSafe`, `sfCb_free_tc_twoZoneExt_safeDiag` (general `lk_sf_free_tc` handling both
     zero/scalar and non-last-ref `lk_inc`'d diagnostic handles via `OwnedDropChain`),
     `SfAssemblyInvLp0Diag`, and `sfCb_teardown_invLp0_{u64,u32,ind_u32}`,
   - `SfLp0ReadOnlyTransfer` (isolating the exact `infer_only = true` null-`lparams` read-only
     invariance of `lk_tc_{ensure_sort,is_prop,is_def_eq}` with `SfAssemblyInvLp0Diag`),
   - Full compiled zero-mock C0 execution specs in `sfCbFullEnv ro Ψ Γalg` for
     `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_def_eq`, `lk_sf_ind_is_def_eq` (`SF-3b`), and the shared
     `Sort 0` `infer_type_core` engine step `sfCb_infer_sort0_step1` (with `lk_sf_ad_check` and
     `lk_sf_ad_is_prop` zero-mock execution specs completed in `UnivCbBridgeWpTop`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack lkZoneCore_update_hdr LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut (lkEnvCountUsed)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
  (lk_tc_ensure_sort lean__tc_ensure_sort lean__tc_ensure_sort_core)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer (lean__tc_infer_type_core)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
  (lk_tc_is_def_eq lean__tc_is_def_eq lean__tc_is_def_eq_core lean__tc_quick_is_def_eq)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkTcCheckLevelSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (sep_cell64_replace)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv (lkDecCoreSpec_nonLastRef_step)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkLevelCheckStructuralLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion lkEnvLiveMemCov)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCbBridgeWpOps leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local macro "mlistO" : tactic =>
  `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)

private theorem lkEnvSlots_entryToSlot_eq {es : BitVec 64} {slots : List LkEnvSlot} :
    lkEnvSlots es slots = lkEnvEntriesMem es (slots.map slotToEntry) :=
  lkEnvSlots_eq_lkEnvEntriesMem es slots

private theorem lkTypeCheckerMem_to_region120_o {tc st lh ln lp : BitVec 64}
    {ds er : BitVec 32} {lps rd mrd fl : BitVec 64} {err pad : BitVec 32}
    {d1 d2 dn hooks nms : BitVec 64} {m : Mem 64}
    (hm : lkTypeCheckerMem tc st lh ln lp ds er lps rd mrd fl err pad d1 d2 dn hooks nms m) :
    region tc 120 m := by
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm
  have e16 : tc + 8#64 + 8#64 = tc + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : tc + 8#64 + 16#64 = tc + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e76 : tc + 72#64 + 4#64 = tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  have e80 : tc + 72#64 + 8#64 = tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have e88 : tc + 72#64 + 16#64 = tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have e96 : tc + 72#64 + 24#64 = tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  rw [e16, e24, e76, e80, e88, e96] at hm
  have h8 : ∀ (a v : BitVec 64) {R : Mem 64 → Prop} {m0 : Mem 64},
      (cell64 a v ⋆ R) m0 → (region a 8 ⋆ R) m0 :=
    fun _ _ _ _ h => sep_mono (fun _ => cell64_to_region) h
  have h4 : ∀ (a : BitVec 64) (v : BitVec 32) {R : Mem 64 → Prop} {m0 : Mem 64},
      (cell (t := i32) a v ⋆ R) m0 → (region a 4 ⋆ R) m0 :=
    fun _ _ _ _ h => sep_mono (fun _ => cell_to_region) h
  have hmg : ∀ {a : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m0 : Mem 64},
      n1 + n2 = n → n ≤ 2 ^ 64 →
      (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m0 → (region a n ⋆ R) m0 := by
    intro a n1 n2 n R m0 hs hl h
    have h' : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) ⋆ R) m0 := by fperm h
    rw [region_merge_eq hs hl] at h'; exact h'
  have r0 := h8 tc st (by fperm hm)
  have r1 := h8 (tc + 8#64) lh (by fperm r0)
  have r2 := h8 (tc + 16#64) ln (by fperm r1)
  have r3 := h8 (tc + 24#64) lp (by fperm r2)
  have r4 := h4 (tc + 32#64) ds (by fperm r3)
  have r5 := h4 (tc + 36#64) er (by fperm r4)
  have r6 := h8 (tc + 40#64) lps (by fperm r5)
  have r7 := h8 (tc + 48#64) rd (by fperm r6)
  have r8 := h8 (tc + 56#64) mrd (by fperm r7)
  have r9 := h8 (tc + 64#64) fl (by fperm r8)
  have r10 := h4 (tc + 72#64) err (by fperm r9)
  have r11 := h4 (tc + 76#64) pad (by fperm r10)
  have r12 := h8 (tc + 80#64) d1 (by fperm r11)
  have r13 := h8 (tc + 88#64) d2 (by fperm r12)
  have r14 := h8 (tc + 96#64) dn (by fperm r13)
  have r15 := h8 (tc + 104#64) hooks (by fperm r14)
  have r16 := h8 (tc + 112#64) nms (by fperm r15)
  have m0 : (region tc 8 ⋆ region (tc + 8#64) 8 ⋆ region (tc + 16#64) 8 ⋆
      region (tc + 24#64) 8 ⋆ region (tc + 32#64) 4 ⋆ region (tc + 36#64) 4 ⋆
      region (tc + 40#64) 8 ⋆ region (tc + 48#64) 8 ⋆ region (tc + 56#64) 8 ⋆
      region (tc + 64#64) 8 ⋆ region (tc + 72#64) 4 ⋆ region (tc + 76#64) 4 ⋆
      region (tc + 80#64) 8 ⋆ region (tc + 88#64) 8 ⋆ region (tc + 96#64) 8 ⋆
      region (tc + 104#64) 8 ⋆ region (tc + 112#64) 8 ⋆ emp) m := by
    rw [sep_emp]; fperm r16
  have m1 := hmg (a := tc) (n1 := 8) (n2 := 8) (n := 16) rfl (by decide) (by fperm m0)
  have m2 := hmg (a := tc) (n1 := 16) (n2 := 8) (n := 24) rfl (by decide) (by fperm m1)
  have m3 := hmg (a := tc) (n1 := 24) (n2 := 8) (n := 32) rfl (by decide) (by fperm m2)
  have m4 := hmg (a := tc) (n1 := 32) (n2 := 4) (n := 36) rfl (by decide) (by fperm m3)
  have m5 := hmg (a := tc) (n1 := 36) (n2 := 4) (n := 40) rfl (by decide) (by fperm m4)
  have m6 := hmg (a := tc) (n1 := 40) (n2 := 8) (n := 48) rfl (by decide) (by fperm m5)
  have m7 := hmg (a := tc) (n1 := 48) (n2 := 8) (n := 56) rfl (by decide) (by fperm m6)
  have m8 := hmg (a := tc) (n1 := 56) (n2 := 8) (n := 64) rfl (by decide) (by fperm m7)
  have m9 := hmg (a := tc) (n1 := 64) (n2 := 8) (n := 72) rfl (by decide) (by fperm m8)
  have m10 := hmg (a := tc) (n1 := 72) (n2 := 4) (n := 76) rfl (by decide) (by fperm m9)
  have m11 := hmg (a := tc) (n1 := 76) (n2 := 4) (n := 80) rfl (by decide) (by fperm m10)
  have m12 := hmg (a := tc) (n1 := 80) (n2 := 8) (n := 88) rfl (by decide) (by fperm m11)
  have m13 := hmg (a := tc) (n1 := 88) (n2 := 8) (n := 96) rfl (by decide) (by fperm m12)
  have m14 := hmg (a := tc) (n1 := 96) (n2 := 8) (n := 104) rfl (by decide) (by fperm m13)
  have m15 := hmg (a := tc) (n1 := 104) (n2 := 8) (n := 112) rfl (by decide) (by fperm m14)
  have m16 := hmg (a := tc) (n1 := 112) (n2 := 8) (n := 120) rfl (by decide) (by fperm m15)
  exact (sep_emp (region tc 120)) ▸ m16

private theorem swap_cell64_exists_o {a v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : (cell64 a v0 ⋆ R) m0) :
    ∃ mR m1, (cell64 a v0 ⋆ Eq mR) m0 ∧ R mR ∧ (cell64 a v1 ⋆ Eq mR) m1 ∧
      (cell64 a v1 ⋆ R) m1 := by
  obtain ⟨mc0, mR, hu0, hd0, hc0, hR⟩ := sep_iff.mp hm0
  have hc0Eq : mc0 = (scalarToBytes i64 v0).At a := hc0.symm
  have hd1 : ((scalarToBytes i64 v1).At a).inter mR = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro q; rw [getElem?_empty]
    cases hq : (((scalarToBytes i64 v1).At a).inter mR)[q]? with
    | none => rfl
    | some _ =>
      have hmi : q ∈ ((scalarToBytes i64 v1).At a).inter mR :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
      rw [inter_eq, mem_inter_iff] at hmi
      have hq0 : q ∈ mc0 := by
        rw [hc0Eq, mem_At_iff, scalarToBytes_length i64 v0]
        rw [mem_At_iff, scalarToBytes_length i64 v1] at hmi; exact hmi.1
      have hbad : q ∈ mc0.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨hq0, hmi.2⟩
      rw [hd0] at hbad; exact absurd hbad (by simp)
  let m1 : Mem 64 := ((scalarToBytes i64 v1).At a).union mR
  exact ⟨mR, m1, sep_iff.mpr ⟨mc0, mR, hu0, hd0, hc0, rfl⟩, hR,
    sep_iff.mpr ⟨(scalarToBytes i64 v1).At a, mR, rfl, hd1, rfl, rfl⟩,
    sep_iff.mpr ⟨(scalarToBytes i64 v1).At a, mR, rfl, hd1, rfl, hR⟩⟩

public section

/-! ## 1. `CodeSpecConj`, Concrete `sfCbExtFrame` / `sfCbKeepMeta`, & Spatial Bridges -/

/-- Conjunction rule for `CodeSpecEnv`: combining two valid postconditions `Q1` (from caller
`hSpec`) and `Q2` (from compiled `CodeSpec.Conforms` + `sfCbFullEnv`) into `Q1 ∧ Q2`. -/
@[expose] def CodeSpecConj (Ψ : CodeSpecEnv) : Prop :=
  ∀ p as bs xs m Q1 Q2 X,
    Ψ p as bs xs m Q1 X → Ψ p as bs xs m Q2 X →
    Ψ p as bs xs m (fun r m' => Q1 r m' ∧ Q2 r m') X

/-- Concrete `SF-3a` `ExtFrame` for real compiled dynamic-`tc` callbacks (`lk_sf_ad_*` &
`lk_sf_ind_is_def_eq`): existentially quantifies mutable `last_err`/`pad`, `SfTcCaches`, and
`lkNameGenMem`, while pinning `(rt, pool, st, envPtr, envVer, tcCtx, hooks, mrd, fuel,
HooksMem, Extra)`! -/
@[expose] def sfCbExtFrame (rt pool st envPtr envVer tcCtx hooks mrd fuel : BitVec 64)
    (HooksMem Extra : Mem 64 → Prop) : Mem 64 → Prop :=
  fun m => ∃ (le pad : BitVec 32) (cs : SfTcCaches) (ngPfx ngIdx : BitVec 64),
    (lkSfCtxMem tcCtx st hooks mrd fuel le pad ⋆
     cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
     lkNameGenMem (st + 24#64) ngPfx ngIdx ⋆
     cs.mem st ⋆
     cell64 (st + 208#64) (lkTcEnvVerTag envPtr envVer) ⋆
     HooksMem ⋆ Extra) m

/-- Concrete `SF-3a` `ExtFrame` for Track-2 static-`tc` verbatim `SfAssemblyCallbackBridgeH`:
extends `sfCbExtFrame` with a pre-allocated `120`-byte `lkTypeCheckerMem tc st ...`! -/
@[expose] def sfCbStaticExtFrame (rt pool st tc envPtr envVer tcCtx hooks mrd fuel : BitVec 64)
    (defSafety : BitVec 32) (natMax : BitVec 64) (HooksMem Extra : Mem 64 → Prop) :
    Mem 64 → Prop :=
  fun m => ∃ (dyn : SfTcDyn),
    (lkTypeCheckerMem tc st dyn.head dyn.numIdx pool defSafety dyn.er dyn.lpP
       dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn hooks natMax ⋆
     sfCbExtFrame rt pool st envPtr envVer tcCtx hooks mrd fuel HooksMem Extra) m

/-- Concrete `KeepMeta` predicate for `sfOpsLkHeapDenFramedWf` (`fun _ => True`), satisfying
`KeepMetaOnFrame` unconditionally for ANY `ExtFrame`! -/
@[expose] def sfCbKeepMeta : Mem 64 → Prop := fun _ => True

theorem sfCbKeepMeta_onFrame (rt : BitVec 64) (ExtFrame : Mem 64 → Prop) :
    KeepMetaOnFrame rt ExtFrame sfCbKeepMeta :=
  keepMetaOnFrame_true rt ExtFrame

/-- Convert `SF-3a`'s well-formed `LkEnv` block into `SF-E1`'s `lkEnvLiveMemVerCov` (separating
the allocator tail padding so it sits untouched in the caller's `Fr.tcFr.mem`)! -/
theorem sfCb_lkEnvBlock_to_verCov {H : LkHeapMap} {R_env : BitVec 64 → Nat}
    {envPtr es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {lkenv : LkEnv} {m : Mem 64}
    (hne : envPtr ≠ 0#64)
    (hqi : ((qi &&& 1#32) != 0#32) = lkenv.quotInit) (htl : tl.toNat = lkenv.trustLevel)
    (hsl : slots.length = cap.toNat)
    (hcne : cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (hsnd : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hcmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hcov : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      HeapReach H (rcSupp R_env) ent.name ∧ HeapReach H (rcSupp R_env) ent.cinfo)
    (hm : (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))) m) :
    (lkEnvLiveMemVerCov H R_env envPtr ver lkenv ⋆
      (if cap = 0#64 then emp
       else region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))) m := by
  have hsplit : ((lkEnvStructMem envPtr es cap len tomb qi tl ⋆
      cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
      cell64 (envPtr + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem es (slots.map slotToEntry))) ⋆
      (if cap = 0#64 then emp
       else region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))) m := by
    by_cases hc : cap = 0#64
    · subst hc; simp only [↓reduceIte, sep_emp, lkEnvFullMem] at hm ⊢; exact hm
    · simp only [hc, ↓reduceIte, lkEnvFullMem, lkEnvSlots_entryToSlot_eq] at hm ⊢; fperm hm
  refine sep_mono (fun m1 hm1 => ?_) hsplit
  refine ⟨⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots.map slotToEntry,
    hqi, htl, by simp [hsl], fun h => (hcne h).1, ?_, ?_, hm1⟩, ?_, ?_⟩
  · intro ent hent hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
    have ⟨hcn, hcc⟩ := hcov s hs hst
    exact ⟨hcn, hcc, hsnd s hs hst⟩
  · intro nm ci hf
    obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨slotToEntry s, List.mem_map.mpr ⟨s, hs, rfl⟩, hst, hnm, hh, hci⟩
  · exact ⟨_, by fperm hm1⟩
  · intro cap' Rc hcap hne0
    have hEq : cap' = cap :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans
        (loadVal_cell64 (by unfold lkEnvStructMem at hm1; fperm hm1)))
    subst hEq; exact ⟨(hcne hne0).2.1, (hcne hne0).2.2⟩

/-- Convert `LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ lkEnvFullMem ... ⋆ tailPad ⋆ R`
back into `SF-3a`'s `SfEnvLiveCoreAt rt H' envPtr lkenv ... ⋆ R`, preserving `LkEnvProbeWf`,
`lkEnvCountUsed`, unused-slot zero names, and `LkHeapLeOn` across any `BorrowStepH`! -/
theorem sfCb_twoZoneExt_to_sfEnvLiveCoreAt {rt envPtr es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {ext : AllocMap} {lkenv : LkEnv} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : envPtr ≠ 0#64)
    (hqi : ((qi &&& 1#32) != 0#32) = lkenv.quotInit) (htl : tl.toNat = lkenv.trustLevel)
    (hsl : slots.length = cap.toNat)
    (hc0 : cap = 0#64 → es = 0#64 ∧ len = 0#64)
    (hcne : cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
      ext es = some (allocCap (cap.toNat * 32)))
    (hcnt : lkEnvCountUsed slots = len.toNat)
    (hpwf : LkEnvProbeWf slots)
    (hsnd : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hcmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hunu : ∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64)
    (hCl : HeapClosed H S) (hLe : LkHeapLeOn S H H')
    (hSlotS : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 → S ent.name ∧ S ent.cinfo)
    (hcsWf : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ R) m) :
    (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ R) m := by
  let EnvMem : Mem 64 → Prop :=
    lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
    (if cap = 0#64 then emp
     else lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32))
  rcases sep_pure_l.mp (by dsimp only [EnvMem]; fperm hm :
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ (EnvMem ⋆ R)) m) with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H' [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ EnvMem ⋆ R)) m)
  have hPemp : ∀ mP, LkPersistMem LkPersistMap.empty mP → emp mP := by
    intro mP hP; rcases hP with ⟨ps, _, hdom, _, hmem⟩
    cases ps with
    | nil => exact hmem
    | cons x _ =>
      obtain ⟨_, hx⟩ := (hdom x).mpr List.mem_cons_self; cases hx
  have hDelIdle : ∀ mD, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes mD →
      LkDelStackIdleMem w.rm w.live mD := fun mD hD => by
    refine ⟨w.delLen, fun hc0 => ?_, fun hpos => ?_⟩
    · have hds0 := (w.cap0 hc0).1
      dsimp only [lkDelStackMem] at hD; rw [ite_eq_left hc0] at hD; exact ⟨hds0, hD⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
      dsimp only [lkDelStackMem] at hD; rw [ite_eq_right (Nat.ne_of_gt hpos)] at hD
      have hlen : w.dsRest.length = w.rm.delCap := by simpa using h5
      refine ⟨w.dsRest, w.dsCapBytes, h1, h2, h3, h4, hlen, ?_⟩
      simpa [array64_nil, sep_emp, w.delLen] using hD
  have hCoreSep : ((((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkHeapObjsMem H' w.addrs) ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes) ⋆
      EnvMem) ⋆ R) m := by
    have h0 : (LkPersistMem LkPersistMap.empty ⋆
        (lkHeapObjsMem LkHeapMap.empty [] ⋆
          ((((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H' w.addrs) ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes) ⋆ EnvMem) ⋆ R))) m := by
      dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW
    have h1 := sep_mono hPemp h0
    rw [sep_comm emp, sep_emp] at h1
    change (emp ⋆ _) m at h1
    rw [sep_comm emp, sep_emp] at h1
    exact h1
  refine sep_mono (fun mC hmC => ?_) hCoreSep
  refine ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH, fun p o hp => ?_,
    hne, hqi, htl, hsl, hc0, fun hc => ?_, hcnt, hpwf, ?_, ?_, hunu, ?_⟩
  · have hw := w.objWf p o (Or.inl hp)
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hcsWf p o hp, hw.2.2.2.2.2.2⟩
  · have h := hcne hc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, w.extra es _ h.2.2.2.2.2⟩
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd ent hent hst
    have ⟨hSn, hSc⟩ := hSlotS ent hent hst
    exact ⟨nm, ci, liveNameIn_mono_on hLe hCl hSn hnm, hh,
      liveCInfoIn_mono_on hLe hCl hSc hci, hcn, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    have ⟨hSn, hSc⟩ := hSlotS ent hent hst
    exact ⟨ent, hent, hst, liveNameIn_mono_on hLe hCl hSn hnm, hh,
      liveCInfoIn_mono_on hLe hCl hSc hci⟩
  · exact sep_mono (fun _ h1 => sep_mono_r (fun _ hD => hDelIdle _ hD) h1) hmC

/-- Extract `(lkConcreteHeapDen rt).cvalHeapOf opsPtr m H` directly from `SfEnvLiveCoreAt rt H ⋆
lkAddDeclTcOpsMem opsPtr ... ⋆ Rest`. -/
theorem sfCb_cvalHeapOf_of_core {rt opsPtr envPtr es cap len tomb ver upGen : BitVec 64}
    {qi tl errBuf pad : BitVec 32} {slots : List LkEnvSlot} {addrs : LkTcCallbackAddrs}
    {H : LkHeapMap} {lkenv : LkEnv} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ Rest) m) :
    (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H := by
  have h1 : (SfEnvLiveCore rt H envPtr lkenv ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ Rest)) m :=
    sep_mono (fun _ hc => ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hc⟩) (by fperm hm)
  obtain ⟨mS, mR, huS, hdS, hS, hR⟩ := sep_iff.mp h1
  rcases hS with ⟨es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    regs, live, rm, addrsH, hnd, hdom, hwf, _, _, _, _, _, _, _, _, _, _, _, hmS⟩
  have hCore : (LkLiveHeapInvCore rt H ⋆
      ((LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆ Eq mR)) m := by
    have hmS' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        (LkDelStackIdleMem rm live ⋆
         (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
          (if cap0 = 0#64 then emp
           else lkEnvSlots es0 slots0 ⋆
                region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                  (allocCap (cap0.toNat * 32) - cap0.toNat * 32))))) mS := by fperm hmS
    have hmS'' := sep_mono (P' := LkLiveHeapInvCore rt H)
      (fun _ hc => ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hc⟩) hmS'
    have t := sep_iff.mpr ⟨mS, mR, huS, hdS, hmS'', rfl⟩
    fperm t
  have hOps : (cell (t := i32) (opsPtr + 48#64) errBuf ⋆
      (cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
       cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
       cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest)) mR := by
    unfold lkAddDeclTcOpsMem at hR; fperm hR
  have hFull : (LkLiveHeapInvCore rt H ⋆
      ((LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
       (cell (t := i32) (opsPtr + 48#64) errBuf ⋆
        (cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
         cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
         cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
         cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest)))) m :=
    sep_mono_r (fun _ h => sep_mono_r (fun _ heq => heq ▸ hOps) h) hCore
  dsimp only [LkConcreteHeapDen.cvalHeapOf, lkConcreteHeapDen]
  exact ⟨errBuf, _, by fperm hFull⟩

/-- Exact `denExpr` preservation across a `BorrowStepH` on `sfOpsLkHeapDenFramedWf` whenever every
live expression in `m` lies in `H` inside the surviving footprint `S`. -/
theorem sfCb_denExpr_mono_of_cvalHeap {rt opsPtr : BitVec 64} {H H' : LkHeapMap}
    {S : BitVec 64 → Prop} {m m1 : Mem 64}
    (hCl : HeapClosed H S) (hLe : LkHeapLeOn S H H')
    (hCval1 : (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H')
    (hCov : ∀ He, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m He →
      ∀ p eE, LiveExprIn He p eE → LiveExprIn H p eE ∧ S p)
    {p : BitVec 64} {eE : LkExpr}
    (he : ∃ He, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m He ∧ LiveExprIn He p eE) :
    ∃ He1, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 He1 ∧ LiveExprIn He1 p eE := by
  obtain ⟨He, hHe, hLiveE⟩ := he
  obtain ⟨hLiveH, hSp⟩ := hCov He hHe p eE hLiveE
  exact ⟨H', hCval1, liveExprIn_mono_on hLe hCl hSp hLiveH⟩

/-! ## 2. Formal `0`-Hypothesis Obstruction Theorems (Honest Obstruction Rule!) -/

/-- **Obstruction 1 (`0` hypotheses!)**: `lk_tc_init` writes `tc->lparams := 0#64`
(`TypeChecker/State.lean:932`), which STRICTLY violates `SfAssemblyInvH` (`SfUnifiedTcBodyAt`
requires `LiveLpsIn H dyn.lpP lps`, forcing `dyn.lpP = 1#64` or a non-null ctor pointer, so
`dyn.lpP ≠ 0#64` ALWAYS!). -/
theorem obstruct_lkTcInit_lparams_zero_not_sfAssemblyInvH
    {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64)
    (hZero : ∃ R, (cell64 (cfg.base.tc + 40#64) 0#64 ⋆ R) m) :
    ¬ SfAssemblyInvH cfg Ψ H Fr Δ lps k m := by
  intro ⟨_, _, ⟨dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlp, _, hmem⟩,
    _, _⟩
  obtain ⟨R, hR⟩ := hZero
  have hEq : dyn.lpP = 0#64 :=
    Option.some.inj ((loadVal_cell64 (by unfold lkTypeCheckerMem at hmem; fperm hmem)).symm.trans
      (loadVal_cell64 hR))
  cases lps with
  | nil => rw [hlp] at hEq; exact absurd hEq (by decide)
  | cons _ _ =>
    rcases hlp with ⟨_, _, hc, _, _⟩
    exact hc.1 hEq

/-- **Obstruction 2 (`0` hypotheses!)**: Real compiled `lk_tc_check_level`
(`TypeChecker/State.lean:1174-1177`) returns `1#32` immediately when `tc->lparams == 0#64` without
checking whether level parameters belong to `lps`. Hence on `u = .param (.str .anonymous "u")` at
`lps = []`, `lkTcCheckLevelSpec` returns `1#32` whereas `lkLevelToVLevel [] u = none`, proving
that NO invariant inhabited at `*(tc + 40#64) = 0#64` can satisfy `TcLowerCicInvH.checkLevel_ok`
against real compiled `lk_tc_check_level`! -/
theorem obstruct_checkLevel_lp0_not_tcLowerCicInvH :
    ∀ (SChkLvl : Spec [i64, i64, i64, i64] [i64]) (tc u : BitVec 64) (m : Mem 64),
      (∃ R, (cell64 (tc + 40#64) 0#64 ⋆ R) m) →
      let uE : LkLevel := .param (.str .anonymous [117])
      lkLevelToVLevel [] uE = none ∧
      ¬ (∀ (Q : Post [i32]),
          (∀ r m', (r ≠ 0#32 → ∃ u', lkLevelToVLevel [] uE = some u') → Q (r, ()) m') →
          lkTcCheckLevelSpec SChkLvl (tc, u, ()) m Q (fun _ _ _ _ => False)) := by
  intro SChkLvl tc u m ⟨R, hR⟩
  refine ⟨rfl, fun h => ?_⟩
  have hSpec := h (fun (r, ()) _ => r ≠ 0#32 → False) (fun r _ hr => fun hne => by
    obtain ⟨_, hc⟩ := hr hne; cases hc)
  dsimp only [lkTcCheckLevelSpec] at hSpec
  rcases hSpec with ⟨lp, R', hlp, hbr⟩
  have hEq : lp = 0#64 :=
    Option.some.inj ((loadVal_cell64 hlp).symm.trans (loadVal_cell64 hR))
  rw [ite_eq_left hEq] at hbr
  exact hbr (by decide)

/-- **Obstruction 3 (`0` hypotheses!)**: Exhibits the explicit separating predicate
`P := fun _ _ m' => ∃ R, (cell (t := i32) errPtr 42#32 ⋆ R) m'` showing why verbatim
`SfAssemblyCallbackBridgeH.check_cb`'s universal `∀ P` transfer from `lk_tc_check` to
`Ψ addrs.checkFn` on the SAME final memory `m1` conflicts with any real compiled `lk_sf_ad_check`
that overwrites `*errPtr := 0#32` from an initially non-zero `*errPtr = 42#32`: `P` holds at `m`
(and is framed unchanged across disjoint `lk_tc_check`), yet `¬ ∃ v raw, P v (raw, ()) m1` holds
at any `m1` where `*errPtr = 0#32`! -/
theorem obstruct_sfAssemblyCallbackBridgeH_vs_real_ad_check :
    ∀ (errPtr : BitVec 64) (m m1 : Mem 64),
      (∃ R, (cell (t := i32) errPtr 42#32 ⋆ R) m) →
      (∃ R1, (cell (t := i32) errPtr 0#32 ⋆ R1) m1) →
      let P : (Nat → Nat) → Post [i64] :=
        fun _ _ m' => ∃ R, (cell (t := i32) errPtr 42#32 ⋆ R) m'
      (∀ v raw, P v (raw, ()) m) ∧ ¬ (∃ v raw, P v (raw, ()) m1) := by
  intro errPtr m m1 hm hm1
  refine ⟨fun _ _ => hm, fun ⟨_, _, R42, h42⟩ => ?_⟩
  obtain ⟨R0, h0⟩ := hm1
  have hEq : (42#32 : BitVec 32) = 0#32 :=
    Option.some.inj ((loadVal_cell (by decide) h42).symm.trans (loadVal_cell (by decide) h0))
  exact absurd hEq (by decide)

/-! ## 3. General Diag-Safe `lk_sf_free_tc`, `SfLp0ReadOnlyTransfer`, & Real C0 Callbacks -/

/-- Exact sequential non-freeing `lk_dec` cleanup step for `tc->diag.{d1,d2,dn}`: lands
deterministically from `H` to `H_clean` with `H ⊆_heap H_clean` (covering BOTH zero/scalar
values with `H_clean = H` AND `lk_inc`'d diagnostic handles returning to the pre-`inc` heap!). -/
inductive SfDiagCleanupStep : LkHeapMap → LkHeapMap → List (BitVec 64) → Prop where
  | nil {H : LkHeapMap} : SfDiagCleanupStep H H []
  | scalar {H H' : LkHeapMap} {d : BitVec 64} {rest : List (BitVec 64)} :
      (d = 0#64 ∨ isTaggedScalar d = true) →
      SfDiagCleanupStep H H' rest →
      SfDiagCleanupStep H H' (d :: rest)
  | nonLast {H H' : LkHeapMap} {d : BitVec 64} {obj : LkHeapObj} {rest : List (BitVec 64)} :
      H d = some obj →
      lkRcIsLastRef obj.hdr.rc = false →
      SfDiagCleanupStep (H.insert d { obj with hdr := lkDecRc1 obj.hdr }) H' rest →
      SfDiagCleanupStep H H' (d :: rest)

/-- Diagnostic-payload drop safety from `H` to `H_clean` at `lk_tc_destroy` time. -/
@[expose] def SfDiagDropSafe (H H_clean : LkHeapMap) (d1 d2 dn : BitVec 64) : Prop :=
  SfDiagCleanupStep H H_clean [d1, d2, dn]

theorem sfDiagDropSafe_zero (H : LkHeapMap) : SfDiagDropSafe H H 0#64 0#64 0#64 :=
  .scalar (Or.inl rfl) (.scalar (Or.inl rfl) (.scalar (Or.inl rfl) .nil))

theorem sfDiagDropSafe_of_zero_or_scalar {H : LkHeapMap} {d1 d2 dn : BitVec 64}
    (h1 : d1 = 0#64 ∨ isTaggedScalar d1 = true)
    (h2 : d2 = 0#64 ∨ isTaggedScalar d2 = true)
    (h3 : dn = 0#64 ∨ isTaggedScalar dn = true) :
    SfDiagDropSafe H H d1 d2 dn :=
  .scalar h1 (.scalar h2 (.scalar h3 .nil))

/-- Combinator lifting `LkExtFramed` across `allocMapUnion`: combines `sfUnifiedCachesWf_extFramed`
(`cs.bufLive` framed by `cs.mem st`) with caller-side `LkExtFramed A_base F_base`! -/
theorem sfCb_lkExtFramed_union {A1 A2 : AllocMap} {F1 F2 : Mem 64 → Prop}
    (h1 : LkExtFramed A1 F1) (h2 : LkExtFramed A2 F2) :
    LkExtFramed (allocMapUnion A1 A2) (F1 ⋆ F2) := by
  intro q c hq m hm
  unfold allocMapUnion at hq
  cases ha1 : A1 q with
  | some c1 =>
    rw [ha1] at hq; injection hq with hc; subst c1
    exact sep_mem_of_left hm (h1 q c ha1)
  | none =>
    rw [ha1] at hq
    exact sep_mem_of_left (by fperm hm : (F2 ⋆ F1) m) (h2 q c hq)

private theorem sfCb_dec_diag_opt_step {rt d : BitVec 64} {rest : List (BitVec 64)}
    {H H_clean : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hChain : SfDiagCleanupStep H H_clean (d :: rest))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hK : ∀ H1 m1, H ⊆_heap H1 →
      SfDiagCleanupStep H1 H_clean rest →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F) m1 → k m1) :
    if d ≠ 0#64 then lkDecCoreSpec (rt, d, ()) m (fun _ => k) (fun _ _ _ _ => False)
    else k m := by
  cases hChain with
  | scalar hsc hRest =>
    by_cases hd0 : d = 0#64
    · rw [ite_eq_right (fun h => h hd0)]
      exact hK H m (LkHeapLe.refl H) hRest hm
    · rw [ite_eq_left hd0]; right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hsc]
      exact hK H m (LkHeapLe.refl H) hRest hm
  | @nonLast _ _ _ obj _ ho hNotLast hRest =>
    rcases sep_pure_l.mp hm with ⟨_, hmC⟩
    obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hmC :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    have hWf := w.objWf d obj (Or.inl ho)
    have hd0 : d ≠ 0#64 := hWf.1
    have hsc : isTaggedScalar d = false := hWf.2.1
    have hrc0 : obj.hdr.rc ≠ 0#32 := hWf.2.2.2.1
    rw [ite_eq_left hd0]; right; dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_right (by simp [hd0, hsc])]
    have hDecProps : (lkDecRc1 obj.hdr).rc ≠ 0#32 ∧ (lkDecRc1 obj.hdr).tag = obj.hdr.tag ∧
        (lkDecRc1 obj.hdr).other = obj.hdr.other := by
      unfold lkDecRc1
      split
      · rename_i h1
        refine ⟨fun he => ?_, rfl, rfl⟩
        have hnat := congrArg BitVec.toNat he
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnat
        omega
      · split
        · rename_i _ h2
          refine ⟨fun he => ?_, rfl, rfl⟩
          have hnat := congrArg BitVec.toNat he
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
          have : 0 < lkRcStickyDrop.toNat := by decide
          have : (0xFFFFFFFF : Nat) < 2 ^ 32 := by decide
          omega
        · exact ⟨hrc0, rfl, rfl⟩
    obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr (hdr' := lkDecRc1 obj.hdr) ho
      hDecProps.1 hDecProps.2.1 hDecProps.2.2 (by fperm hmC :
        (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    refine ⟨obj.hdr, G, hNotLast, hmG, fun m1 hm1 => ?_⟩
    have hm1C := hRe m1 hm1
    have hm1E : (LkTwoZoneExtInv rt (H.insert d { obj with hdr := lkDecRc1 obj.hdr })
        LkPersistMap.empty ext ⋆ F) m1 := sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hm1C⟩
    have hLe : H ⊆_heap H.insert d { obj with hdr := lkDecRc1 obj.hdr } := by
      intro p o _ hp
      by_cases hpd : p = d
      · subst p; rw [ho] at hp; injection hp with hp; subst hp
        refine ⟨{ obj with hdr := lkDecRc1 obj.hdr }, by simp [LkHeapMap.insert], rfl,
          hDecProps.2.1, hDecProps.2.2, ?_⟩
        unfold lkDecRc1; split
        · rfl
        · split <;> rfl
      · exact ⟨o, by simp [LkHeapMap.insert, hpd, hp], rfl, rfl, rfl, rfl⟩
    exact hK _ m1 hLe hRest hm1E

/-- General diag-safe `lk_sf_free_tc` on `LkTwoZoneExtInv`: safely destroys and frees dynamic `tc`
under ANY `SfDiagDropSafe H H_clean d1 d2 dn` (both zero/scalar AND non-last-ref `lk_inc`'d
diagnostic handles!), landing deterministically at `H_clean` with `H ⊆_heap H_clean`! -/
theorem sfCb_free_tc_twoZoneExt_safeDiag {rt pool st tc ln : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fl : BitVec 64} {err pad : BitVec 32} {d1 d2 dn hooks nms : BitVec 64}
    {cap : Nat} {H H_clean : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (htc : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hext : ext tc = some cap)
    (hExtFr : LkExtFramed (ext.erase tc) (cell64 st rt ⋆ F))
    (hSafe : SfDiagDropSafe H H_clean d1 d2 dn)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 ln pool ds er lps rd mrd fl err pad d1 d2 dn hooks nms ⋆
      region (tc + 120#64) (cap - 120) ⋆ cell64 st rt ⋆ F) m)
    (hQ : ∀ m', H ⊆_heap H_clean →
      (LkTwoZoneExtInv rt H_clean LkPersistMap.empty (ext.erase tc) ⋆ cell64 st rt ⋆ F) m' →
      Q () m') :
    sfCbFreeTcSpec (tc, ()) m Q X := by
  dsimp only [sfCbFreeTcSpec, lkSfFreeTcSpec, lkCps]
  rw [ite_eq_right htc]
  refine ⟨st, rt, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  dsimp only [lkTcDestroySpec, lkTcClearErrSpec]
  refine ⟨st, rt, err, pad, d1, d2, dn, _, by unfold lkTypeCheckerMem at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  let Rest : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 st rt ⋆ lkLocalCtxMem (tc + 8#64) 1#64 ln pool ⋆
    cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
    cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) mrd ⋆
    cell64 (tc + 64#64) fl ⋆ lkKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
    cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆
    region (tc + 120#64) (cap - 120) ⋆ F
  refine sfCb_dec_diag_opt_step (F := Rest) hSafe (by dsimp only [Rest]; fperm hm1)
    fun H1 m2 hLe1 hCh1 hm2 => ?_
  refine sfCb_dec_diag_opt_step (F := Rest) hCh1 hm2 fun H2 m3 hLe2 hCh2 hm3 => ?_
  refine sfCb_dec_diag_opt_step (F := Rest) hCh2 hm3 fun H3 m4 hLe3 hCh3 hm4 => ?_
  cases hCh3
  dsimp only [Rest] at hm4
  refine ⟨st, rt, _, by fperm hm4, ?_⟩
  dsimp only [lkLctxDestroySpec]
  refine ⟨1#64, ln, pool, _, by fperm hm4, fun m5 hm5 => ?_⟩
  right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
  refine ⟨lps, hooks, _, by fperm hm5, fun m6 hm6 => ?_⟩
  have htc6 : (lkTypeCheckerMem tc st 1#64 0#64 pool ds er 0#64 rd mrd fl 0#32 pad
      0#64 0#64 0#64 0#64 nms ⋆
      (LkTwoZoneExtInv rt H_clean LkPersistMap.empty ext ⋆ region (tc + 120#64) (cap - 120) ⋆
       cell64 st rt ⋆ F)) m6 := by unfold lkTypeCheckerMem; fperm hm6
  have hreg120 := sep_mono (fun _ => lkTypeCheckerMem_to_region120_o) htc6
  have hregCap : (region tc cap ⋆
      (LkTwoZoneExtInv rt H_clean LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m6 := by
    have h0 : ((region tc 120 ⋆ region (tc + 120#64) (cap - 120)) ⋆
        (LkTwoZoneExtInv rt H_clean LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m6 := by
      fperm hreg120
    rw [region_merge_eq (by omega : 120 + (cap - 120) = cap) hfit] at h0; exact h0
  exact lkTwoZoneExt_free_buf htc (by omega) hext hExtFr (by fperm hregCap) fun m7 hm7 =>
    hQ m7 (hLe1.trans (hLe2.trans hLe3)) (by fperm hm7)

/-- `SfAssemblyInvLp0` paired with `SfDiagDropSafe H H_clean d1 d2 dn` on `*(tc + 80/88/96)`:
covers BOTH clean/OOM states (`H_clean = H`, `d1 = d2 = dn = 0#64`) AND live diagnostic error
states (`lk_tc_set_err` `lk_inc`'d `dn`, with `lk_sf_free_tc` restoring `H_clean`)! -/
@[expose] def SfAssemblyInvLp0Diag {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H H_clean : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (m : Mem 64) : Prop :=
  SfAssemblyInvLp0 cfg Ψ H Fr Δ lps k m ∧
  ∃ d1 d2 dn R,
    (cell64 (cfg.base.tc + 80#64) d1 ⋆ cell64 (cfg.base.tc + 88#64) d2 ⋆
     cell64 (cfg.base.tc + 96#64) dn ⋆ R) m ∧
    SfDiagDropSafe H H_clean d1 d2 dn

/-- Exact read-only null-`lparams` transfer interface for the `3` `infer_only = true` engine entry
points (`lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`) that NEVER call
`lk_tc_check_level` and NEVER touch `tc + 40#64`, preserving `SfAssemblyInvLp0Diag`! -/
structure SfLp0ReadOnlyTransfer {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) :
    Prop where
  ensureSort_lp0 : ∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps →
    SfAssemblyInvLp0Diag cfg Ψ H H Fr Δ lps k m →
    LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    sfAssemblyFullEnv Ψ Γalg "lk_tc_ensure_sort" t3 t1 (cfg.base.tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
        SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H_cl r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X
  isProp_lp0 : ∀ {H S Fr k Δ lps e eE m X}, okV lps →
    SfAssemblyInvLp0Diag cfg Ψ H H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
    (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
    sfAssemblyFullEnv Ψ Γalg "lk_tc_is_prop" t2 [i32] (cfg.base.tc, e, ()) m
      (fun (res, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
        SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr Δ lps k m' ∧
        (res = 1#32 →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X
  isDefEq_lp0 : ∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps →
    SfAssemblyInvLp0Diag cfg Ψ H H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    sfAssemblyFullEnv Ψ Γalg "lk_tc_is_def_eq" t3 [i32] (cfg.base.tc, t, s, ()) m
      (fun (res, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
        SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr Δ lps k m' ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X

private theorem sfCb_teardown_diag_eq {tc : BitVec 64} {dyn : SfTcDyn} {d1 d2 dn : BitVec 64}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (lkKernelDiagMem (tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆ R1) m)
    (hm2 : (cell64 (tc + 80#64) d1 ⋆ cell64 (tc + 88#64) d2 ⋆ cell64 (tc + 96#64) dn ⋆ R2) m) :
    dyn.d1 = d1 ∧ dyn.d2 = d2 ∧ dyn.dn = dn := by
  unfold lkKernelDiagMem at hm1
  have e80 : tc + 72#64 + 8#64 = tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have e88 : tc + 72#64 + 16#64 = tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have e96 : tc + 72#64 + 24#64 = tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  rw [e80, e88, e96] at hm1
  exact ⟨
    Option.some.inj ((loadVal_cell64 (by fperm hm1)).symm.trans (loadVal_cell64 (by fperm hm2))),
    Option.some.inj ((loadVal_cell64 (by fperm hm1)).symm.trans (loadVal_cell64 (by fperm hm2))),
    Option.some.inj ((loadVal_cell64 (by fperm hm1)).symm.trans (loadVal_cell64 (by fperm hm2)))⟩

/-- Post-call `SfAssemblyInvLp0Diag` teardown bundle: extracts `tc->diag.err`, updates `*outErr`,
and frees `tc` cleanly back into `LkTwoZoneExtInv` via `sfCb_free_tc_twoZoneExt_safeDiag` (with
automatic cache framing from `sfUnifiedCachesWf_extFramed` + `hFrBase`)! -/
theorem sfCb_teardown_invLp0_u64 {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H H_clean Fr lps k m}
    {tcCap : Nat} {A_base : AllocMap} {F_base : Mem 64 → Prop}
    {outErr : BitVec 64} {oldErr : BitVec 32} {fb : BitVec 32} {r : BitVec 64} {Q : Post [i64]}
    (htc0 : cfg.base.tc ≠ 0#64) (h120 : 120 ≤ tcCap) (hfit : tcCap ≤ 2 ^ 64)
    (hFrA : Fr.tcFr.allocs = A_base.insert cfg.base.tc tcCap)
    (hFrM : Fr.tcFr.mem = (region (cfg.base.tc + 120#64) (tcCap - 120) ⋆
      cell (t := i32) outErr oldErr ⋆ F_base))
    (hout0 : outErr ≠ 0#64)
    (hAbaseNone : A_base cfg.base.tc = none)
    (hFrBase : LkExtFramed A_base F_base)
    (hm : SfAssemblyInvLp0Diag cfg Ψ H H_clean Fr .empty lps k m)
    (hQ : ∀ (te : BitVec 32) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
        (ngPfx ngIdx : BitVec 64) (R_ext : BitVec 64 → Nat) (m4 : Mem 64),
      let e0 := lkSfTcErrToAdErr te
      let err := if r = 0#64 ∧ e0 = 0#32 then fb else e0
      LkHeapWf H → LkHeapNoDanglingH H → (∀ p o, H p = some o → LkObjCsSzWf o) →
      LkRcInv H (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R_ext p) →
      (LkTwoZoneExtInv cfg.base.rt H_clean LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H_clean cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ cell (t := i32) outErr err ⋆ F_base) m4 →
      Q (r, ()) m4) :
    ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (cfg.base.tc + 72#64) te ⋆ R) m ∧
      let e0 := lkSfTcErrToAdErr te
      let err := if r = 0#64 ∧ e0 = 0#32 then fb else e0
      sfWriteOptU32 outErr err m (fun m3 =>
        lkCps sfCbFreeTcSpec (cfg.base.tc, ()) (fun () m4 => Q (r, ()) m4) m3) := by
  obtain ⟨⟨lp0, R0, hm0, hR0Inv⟩, d1, d2, dn, Rdiag, hmDiag, hSafe⟩ := hm
  obtain ⟨mR0, m_lp, hm0Eq, _, hm_lpEq, hm_lp⟩ := swap_cell64_exists_o (v1 := lp0) hm0
  rcases hR0Inv m_lp hm_lp with
    ⟨fv, R_ext, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, _, _,
    _, hcs0, hrc, hRlive, hcsWf, _, _, _, hch, _, _, _, _, hmem_lp⟩, _, _⟩
  have hhd1 : dyn.head = 1#64 := hch
  have hlpEq : dyn.lpP = lp0 :=
    Option.some.inj
      ((loadVal_cell64 (by unfold lkTypeCheckerMem at hmem_lp; fperm hmem_lp)).symm.trans
      (loadVal_cell64 hm_lpEq))
  subst hlpEq
  let TcNoLp : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    cell64 cfg.base.tc cfg.base.st ⋆
    lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
    cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
    cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hm_0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er 0#64 dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m := by
    have h0 := sep_cell64_replace (P := TcNoLp)
      (by unfold lkTypeCheckerMem at hmem_lp; dsimp only [TcNoLp]; fperm hmem_lp) hm_lpEq hm0Eq
    dsimp only [TcNoLp] at h0; unfold lkTypeCheckerMem; fperm h0
  obtain ⟨hde1, hde2, hden⟩ := sfCb_teardown_diag_eq
    (by unfold lkTypeCheckerMem at hm_0; fperm hm_0) hmDiag
  have hSafe' : SfDiagDropSafe H H_clean dyn.d1 dyn.d2 dyn.dn := by
    rw [hde1, hde2, hden]; exact hSafe
  refine ⟨dyn.err, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm_0; fperm hm_0, ?_⟩
  dsimp only [sfWriteOptU32]
  rw [ite_eq_right hout0]
  have hm_0' := hm_0
  rw [hFrA, hFrM] at hm_0'
  refine ⟨oldErr, _, by fperm hm_0', fun m3 hm3 => ?_⟩
  have hcsTcNone : cs.bufLive cfg.base.tc = none := by
    rcases hdisj cfg.base.tc with h | h
    · exact h
    · rw [hFrA, AllocMap.insert_self] at h; cases h
  have hExtSome : allocMapUnion cs.bufLive (A_base.insert cfg.base.tc tcCap) cfg.base.tc =
      some tcCap := by
    simp [allocMapUnion, hcsTcNone, AllocMap.insert_self]
  have hEraseEq : (allocMapUnion cs.bufLive (A_base.insert cfg.base.tc tcCap)).erase cfg.base.tc =
      allocMapUnion cs.bufLive A_base := by
    funext p
    by_cases hp : p = cfg.base.tc
    · subst p; simp [AllocMap.erase, allocMapUnion, hcsTcNone, hAbaseNone]
    · simp [AllocMap.erase, allocMapUnion, AllocMap.insert, hp]
  have hFrUnion := sfCb_lkExtFramed_union (sfUnifiedCachesWf_extFramed (st := cfg.base.st) hcsWf)
    hFrBase
  let errW : BitVec 32 :=
    if r = 0#64 ∧ lkSfTcErrToAdErr dyn.err = 0#32 then fb else lkSfTcErrToAdErr dyn.err
  let Frest : Mem 64 → Prop :=
    cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ cell (t := i32) outErr errW ⋆ F_base
  refine sfCb_free_tc_twoZoneExt_safeDiag (rt := cfg.base.rt) (st := cfg.base.st) (F := Frest)
    (X := fun _ _ _ _ => False) htc0 h120 hfit hExtSome
    (by
      rw [hEraseEq]
      intro q c hq mF hmF
      exact sep_mem_of_left (by
        dsimp only [Frest] at hmF
        fperm hmF :
          ((cs.mem cfg.base.st ⋆ F_base) ⋆
           (cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
            cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
            lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
            cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
            lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            SfUnifiedHooksMem cfg Ψ ⋆ cell (t := i32) outErr errW)) mF)
        (hFrUnion q c hq))
    hSafe' (by rw [hhd1] at hm3; dsimp only [Frest, errW]; fperm hm3) fun m4 hLeCl hm4 => ?_
  rw [hEraseEq] at hm4
  have hEnvLift := sep_mono
    (fun _ hx => lkEnvLiveMemVerCov_mono_on hnd
      (fun p hp => hRlive p (by dsimp only [rcSupp, rcFull] at hp ⊢; omega)) hLeCl.to_on hx)
    (by dsimp only [Frest, errW] at hm4; fperm hm4 :
      (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m4)
  exact hQ dyn.err cs R_pin ngPfx ngIdx R_ext m4 hwf hnd hcs0 hrc (by fperm hEnvLift)

/-- Post-call `SfAssemblyInvLp0Diag` teardown bundle for `u32`-returning callbacks
(`lk_sf_ad_is_prop` & `lk_sf_ad_is_def_eq`)! -/
theorem sfCb_teardown_invLp0_u32 {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H H_clean Fr lps k m}
    {tcCap : Nat} {A_base : AllocMap} {F_base : Mem 64 → Prop}
    {outErr : BitVec 64} {oldErr : BitVec 32} {r : BitVec 32} {Q : Post [i32]}
    (htc0 : cfg.base.tc ≠ 0#64) (h120 : 120 ≤ tcCap) (hfit : tcCap ≤ 2 ^ 64)
    (hFrA : Fr.tcFr.allocs = A_base.insert cfg.base.tc tcCap)
    (hFrM : Fr.tcFr.mem = (region (cfg.base.tc + 120#64) (tcCap - 120) ⋆
      cell (t := i32) outErr oldErr ⋆ F_base))
    (hout0 : outErr ≠ 0#64)
    (hAbaseNone : A_base cfg.base.tc = none)
    (hFrBase : LkExtFramed A_base F_base)
    (hm : SfAssemblyInvLp0Diag cfg Ψ H H_clean Fr .empty lps k m)
    (hQ : ∀ (ret errW : BitVec 32) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
        (ngPfx ngIdx : BitVec 64) (R_ext : BitVec 64 → Nat) (m4 : Mem 64),
      (errW = 0#32 → ret ≠ 0#32 → r = 1#32) →
      LkHeapWf H → LkHeapNoDanglingH H → (∀ p o, H p = some o → LkObjCsSzWf o) →
      LkRcInv H (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R_ext p) →
      (LkTwoZoneExtInv cfg.base.rt H_clean LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H_clean cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ cell (t := i32) outErr errW ⋆ F_base) m4 →
      Q (ret, ()) m4) :
    if r = 2#32 then
      ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (cfg.base.tc + 72#64) te ⋆ R) m ∧
        let e0 := lkSfTcErrToAdErr te
        sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m (fun m3 =>
          lkCps sfCbFreeTcSpec (cfg.base.tc, ()) (fun () m4 => Q (0#32, ()) m4) m3)
    else
      sfWriteOptU32 outErr 0#32 m (fun m3 =>
        lkCps sfCbFreeTcSpec (cfg.base.tc, ())
          (fun () m4 => Q (if r = 1#32 then 1#32 else 0#32, ()) m4) m3) := by
  obtain ⟨⟨lp0, R0, hm0, hR0Inv⟩, d1, d2, dn, Rdiag, hmDiag, hSafe⟩ := hm
  obtain ⟨mR0, m_lp, hm0Eq, _, hm_lpEq, hm_lp⟩ := swap_cell64_exists_o (v1 := lp0) hm0
  rcases hR0Inv m_lp hm_lp with
    ⟨fv, R_ext, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, _, _,
    _, hcs0, hrc, hRlive, hcsWf, _, _, _, hch, _, _, _, _, hmem_lp⟩, _, _⟩
  have hhd1 : dyn.head = 1#64 := hch
  have hlpEq : dyn.lpP = lp0 :=
    Option.some.inj
      ((loadVal_cell64 (by unfold lkTypeCheckerMem at hmem_lp; fperm hmem_lp)).symm.trans
      (loadVal_cell64 hm_lpEq))
  subst hlpEq
  let TcNoLp : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    cell64 cfg.base.tc cfg.base.st ⋆
    lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
    cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
    cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hm_0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er 0#64 dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m := by
    have h0 := sep_cell64_replace (P := TcNoLp)
      (by unfold lkTypeCheckerMem at hmem_lp; dsimp only [TcNoLp]; fperm hmem_lp) hm_lpEq hm0Eq
    dsimp only [TcNoLp] at h0; unfold lkTypeCheckerMem; fperm h0
  obtain ⟨hde1, hde2, hden⟩ := sfCb_teardown_diag_eq
    (by unfold lkTypeCheckerMem at hm_0; fperm hm_0) hmDiag
  have hSafe' : SfDiagDropSafe H H_clean dyn.d1 dyn.d2 dyn.dn := by
    rw [hde1, hde2, hden]; exact hSafe
  have hm_0' := hm_0
  rw [hFrA, hFrM] at hm_0'
  have hcsTcNone : cs.bufLive cfg.base.tc = none := by
    rcases hdisj cfg.base.tc with h | h
    · exact h
    · rw [hFrA, AllocMap.insert_self] at h; cases h
  have hExtSome : allocMapUnion cs.bufLive (A_base.insert cfg.base.tc tcCap) cfg.base.tc =
      some tcCap := by
    simp [allocMapUnion, hcsTcNone, AllocMap.insert_self]
  have hEraseEq : (allocMapUnion cs.bufLive (A_base.insert cfg.base.tc tcCap)).erase cfg.base.tc =
      allocMapUnion cs.bufLive A_base := by
    funext p
    by_cases hp : p = cfg.base.tc
    · subst p; simp [AllocMap.erase, allocMapUnion, hcsTcNone, hAbaseNone]
    · simp [AllocMap.erase, allocMapUnion, AllocMap.insert, hp]
  have hFrUnion := sfCb_lkExtFramed_union (sfUnifiedCachesWf_extFramed (st := cfg.base.st) hcsWf)
    hFrBase
  have hRunFree : ∀ (ret errW : BitVec 32), (errW = 0#32 → ret ≠ 0#32 → r = 1#32) →
      sfWriteOptU32 outErr errW m (fun m3 =>
        lkCps sfCbFreeTcSpec (cfg.base.tc, ()) (fun () m4 => Q (ret, ()) m4) m3) :=
    fun ret errW hOk => by
      dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
      refine ⟨oldErr, _, by fperm hm_0', fun m3 hm3 => ?_⟩
      let Frest : Mem 64 → Prop :=
        cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ cell (t := i32) outErr errW ⋆ F_base
      refine sfCb_free_tc_twoZoneExt_safeDiag (rt := cfg.base.rt) (st := cfg.base.st) (F := Frest)
        (X := fun _ _ _ _ => False) htc0 h120 hfit hExtSome
        (by
          rw [hEraseEq]
          intro q c hq mF hmF
          exact sep_mem_of_left (by
            dsimp only [Frest] at hmF
            fperm hmF :
              ((cs.mem cfg.base.st ⋆ F_base) ⋆
               (cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
                lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
                cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                SfUnifiedHooksMem cfg Ψ ⋆ cell (t := i32) outErr errW)) mF)
            (hFrUnion q c hq))
        hSafe' (by rw [hhd1] at hm3; dsimp only [Frest]; fperm hm3) fun m4 hLeCl hm4 => ?_
      rw [hEraseEq] at hm4
      have hEnvLift := sep_mono
        (fun _ hx => lkEnvLiveMemVerCov_mono_on hnd
          (fun p hp => hRlive p (by dsimp only [rcSupp, rcFull] at hp ⊢; omega)) hLeCl.to_on hx)
        (by dsimp only [Frest] at hm4; fperm hm4 :
          (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m4)
      exact hQ ret errW cs R_pin ngPfx ngIdx R_ext m4 hOk hwf hnd hcs0 hrc (by fperm hEnvLift)
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    refine ⟨dyn.err, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm_0; fperm hm_0, ?_⟩
    exact hRunFree 0#32 _ (fun _ h => absurd rfl h)
  · rw [ite_eq_right hr2]
    exact hRunFree (if r = 1#32 then 1#32 else 0#32) 0#32 fun _ hne => by
      by_cases h1 : r = 1#32
      · exact h1
      · rw [ite_eq_right h1] at hne; exact absurd rfl hne

/-- Post-call `SfAssemblyInvLp0Diag` teardown bundle for `SF-3b`'s `lk_sf_ind_is_def_eq` (writes
`ctx->last_err` at `ctx + 32#64` on non-zero `tc->diag.err`, then frees `tc` cleanly!). -/
theorem sfCb_teardown_invLp0_ind_u32 {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H H_clean Fr lps k m}
    {tcCap : Nat} {A_base : AllocMap} {F_base : Mem 64 → Prop}
    {ctx mrd fuel : BitVec 64} {oldLe pad : BitVec 32} {r : BitVec 32} {Q : Post [i32]}
    (htc0 : cfg.base.tc ≠ 0#64) (h120 : 120 ≤ tcCap) (hfit : tcCap ≤ 2 ^ 64)
    (hFrA : Fr.tcFr.allocs = A_base.insert cfg.base.tc tcCap)
    (hFrM : Fr.tcFr.mem = (region (cfg.base.tc + 120#64) (tcCap - 120) ⋆
      lkSfCtxMem ctx cfg.base.st cfg.base.hooks mrd fuel oldLe pad ⋆ F_base))
    (hAbaseNone : A_base cfg.base.tc = none)
    (hFrBase : LkExtFramed A_base F_base)
    (hm : SfAssemblyInvLp0Diag cfg Ψ H H_clean Fr .empty lps k m)
    (hQ : ∀ (leW : BitVec 32) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
        (ngPfx ngIdx : BitVec 64) (R_ext : BitVec 64 → Nat) (m4 : Mem 64),
      LkHeapWf H → LkHeapNoDanglingH H → (∀ p o, H p = some o → LkObjCsSzWf o) →
      LkRcInv H (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R_ext p) →
      (LkTwoZoneExtInv cfg.base.rt H_clean LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H_clean cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ ⋆
       lkSfCtxMem ctx cfg.base.st cfg.base.hooks mrd fuel leW pad ⋆ F_base) m4 →
      Q (r, ()) m4) :
    ∃ (te : BitVec 32) (R1 : Mem 64 → Prop),
      (cell (t := i32) (cfg.base.tc + 72#64) te ⋆ R1) m ∧
      if te ≠ 0#32 then
        let mapped := lkSfTcErrToAdErr te
        ∃ (oldLe' : BitVec 32) (R2 : Mem 64 → Prop),
          (cell (t := i32) (ctx + 32#64) oldLe' ⋆ R2) m ∧
          if mapped = 15#32 ∨ oldLe' = 0#32 then
            ∀ m3, (cell (t := i32) (ctx + 32#64) mapped ⋆ R2) m3 →
              lkCps sfCbFreeTcSpec (cfg.base.tc, ()) (fun () m4 => Q (r, ()) m4) m3
          else lkCps sfCbFreeTcSpec (cfg.base.tc, ()) (fun () m4 => Q (r, ()) m4) m
      else lkCps sfCbFreeTcSpec (cfg.base.tc, ()) (fun () m4 => Q (r, ()) m4) m := by
  obtain ⟨⟨lp0, R0, hm0, hR0Inv⟩, d1, d2, dn, Rdiag, hmDiag, hSafe⟩ := hm
  obtain ⟨mR0, m_lp, hm0Eq, _, hm_lpEq, hm_lp⟩ := swap_cell64_exists_o (v1 := lp0) hm0
  rcases hR0Inv m_lp hm_lp with
    ⟨fv, R_ext, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, _, _,
    _, hcs0, hrc, hRlive, hcsWf, _, _, _, hch, _, _, _, _, hmem_lp⟩, _, _⟩
  have hhd1 : dyn.head = 1#64 := hch
  have hlpEq : dyn.lpP = lp0 :=
    Option.some.inj
      ((loadVal_cell64 (by unfold lkTypeCheckerMem at hmem_lp; fperm hmem_lp)).symm.trans
      (loadVal_cell64 hm_lpEq))
  subst hlpEq
  let TcNoLp : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    cell64 cfg.base.tc cfg.base.st ⋆
    lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
    cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
    cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hm_0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er 0#64 dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m := by
    have h0 := sep_cell64_replace (P := TcNoLp)
      (by unfold lkTypeCheckerMem at hmem_lp; dsimp only [TcNoLp]; fperm hmem_lp) hm_lpEq hm0Eq
    dsimp only [TcNoLp] at h0; unfold lkTypeCheckerMem; fperm h0
  obtain ⟨hde1, hde2, hden⟩ := sfCb_teardown_diag_eq
    (by unfold lkTypeCheckerMem at hm_0; fperm hm_0) hmDiag
  have hSafe' : SfDiagDropSafe H H_clean dyn.d1 dyn.d2 dyn.dn := by
    rw [hde1, hde2, hden]; exact hSafe
  have hm_0' := hm_0
  rw [hFrA, hFrM] at hm_0'
  have hcsTcNone : cs.bufLive cfg.base.tc = none := by
    rcases hdisj cfg.base.tc with h | h
    · exact h
    · rw [hFrA, AllocMap.insert_self] at h; cases h
  have hExtSome : allocMapUnion cs.bufLive (A_base.insert cfg.base.tc tcCap) cfg.base.tc =
      some tcCap := by
    simp [allocMapUnion, hcsTcNone, AllocMap.insert_self]
  have hEraseEq : (allocMapUnion cs.bufLive (A_base.insert cfg.base.tc tcCap)).erase cfg.base.tc =
      allocMapUnion cs.bufLive A_base := by
    funext p
    by_cases hp : p = cfg.base.tc
    · subst p; simp [AllocMap.erase, allocMapUnion, hcsTcNone, hAbaseNone]
    · simp [AllocMap.erase, allocMapUnion, AllocMap.insert, hp]
  have hFrUnion := sfCb_lkExtFramed_union (sfUnifiedCachesWf_extFramed (st := cfg.base.st) hcsWf)
    hFrBase
  have hDoFree : ∀ (leW : BitVec 32) (m3 : Mem 64),
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
         (allocMapUnion cs.bufLive (A_base.insert cfg.base.tc tcCap)) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st 1#64 dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er 0#64 dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
         dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       region (cfg.base.tc + 120#64) (tcCap - 120) ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ ⋆
       lkSfCtxMem ctx cfg.base.st cfg.base.hooks mrd fuel leW pad ⋆ F_base) m3 →
      lkCps sfCbFreeTcSpec (cfg.base.tc, ()) (fun () m4 => Q (r, ()) m4) m3 := fun leW m3 hm3 => by
    let Frest : Mem 64 → Prop :=
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆
      lkSfCtxMem ctx cfg.base.st cfg.base.hooks mrd fuel leW pad ⋆ F_base
    refine sfCb_free_tc_twoZoneExt_safeDiag (rt := cfg.base.rt) (st := cfg.base.st) (F := Frest)
      (X := fun _ _ _ _ => False) htc0 h120 hfit hExtSome
      (by
        rw [hEraseEq]
        intro q c hq mF hmF
        exact sep_mem_of_left (by
          dsimp only [Frest] at hmF
          fperm hmF :
            ((cs.mem cfg.base.st ⋆ F_base) ⋆
             (cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
              SfUnifiedHooksMem cfg Ψ ⋆
              lkSfCtxMem ctx cfg.base.st cfg.base.hooks mrd fuel leW pad)) mF)
          (hFrUnion q c hq))
      hSafe' (by dsimp only [Frest]; fperm hm3) fun m4 hLeCl hm4 => ?_
    rw [hEraseEq] at hm4
    have hEnvLift := sep_mono
      (fun _ hx => lkEnvLiveMemVerCov_mono_on hnd
        (fun p hp => hRlive p (by dsimp only [rcSupp, rcFull] at hp ⊢; omega)) hLeCl.to_on hx)
      (by dsimp only [Frest] at hm4; fperm hm4 :
        (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m4)
    exact hQ leW cs R_pin ngPfx ngIdx R_ext m4 hwf hnd hcs0 hrc (by fperm hEnvLift)
  refine ⟨dyn.err, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm_0; fperm hm_0, ?_⟩
  by_cases hte : dyn.err ≠ 0#32
  · rw [ite_eq_left hte]
    refine ⟨oldLe, _, by unfold lkSfCtxMem at hm_0'; fperm hm_0', ?_⟩
    by_cases hcond : lkSfTcErrToAdErr dyn.err = 15#32 ∨ oldLe = 0#32
    · rw [ite_eq_left hcond]; intro m3 hm3
      exact hDoFree (lkSfTcErrToAdErr dyn.err) m3
        (by rw [hhd1] at hm3; unfold lkSfCtxMem; fperm hm3)
    · rw [ite_eq_right hcond]
      exact hDoFree oldLe m (by rw [hhd1] at hm_0'; fperm hm_0')
  · rw [ite_eq_right hte]
    exact hDoFree oldLe m (by rw [hhd1] at hm_0'; fperm hm_0')

/-! ## 4. General Real Compiled C0 Exec Primitives (`0` Mocks, Arbitrary `ro, Ψ, Γalg`) -/

/-- **Real Compiled `lk_sf_ad_ensure_sort` Execution on Any Live `Sort` Object (`0` Mocks,
Arbitrary `ro, Ψ, Γalg`, including `Γalg := False`!)**! -/
theorem sfCb_exec_ad_ensure_sort_sort {ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel pSort tyPtr outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {oSort : LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hout0 : outErr ≠ 0#64)
    (hp0 : pSort ≠ 0#64) (hpSort : H pSort = some oSort) (hpNs : isTaggedScalar pSort = false)
    (hpTag : oSort.hdr.tag = 3#8)
    (hExtFr : ∀ (errW : BitVec 32), LkExtFramed ext
      (cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell (t := i32) outErr oldErr ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell (t := i32) outErr 15#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m2 →
      Q (0#64, ()) m2)
    (hOkQ : ∀ m4,
      (LkTwoZoneExtInv rt (H.incAtN pSort 1) LkPersistMap.empty ext ⋆
       cell (t := i32) outErr 0#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m4 →
      Q (pSort, ()) m4) :
    sfCbFullEnv ro Ψ Γalg "lk_sf_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, pSort, tyPtr, outErr, ()) m Q X := by
  apply (sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg).2.2.1
  dsimp only [lkSfAdExprCbSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hm) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
    exact ⟨oldErr, _, by fperm hm1, fun m2 hm2 => hOomQ m2 (by fperm hm2)⟩
  · rw [ite_eq_right htc0]
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hC := sfAssemblyCore_compiledCalleeEnv Ψ
    have hmemLk : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistO
    have hmemS : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistO
    have hmemLn : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistO
    have hExTag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
    have hExInc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
    have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
    dsimp only [sfAsmCallSpec]
    refine sfAssemblyFullEnv_of_fullRec Ψ Γalg (k := 3) (fn := lk_tc_ensure_sort)
      (lkTcFullRecMod_mem_core hmemLk) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort) hmemLk ?_
    dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec, cWrapExpE]
    refine ⟨st, _, by unfold lkTypeCheckerMem at hm1; fperm hm1,
      rt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_core hmemS) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmemS ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemLn) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmemLn ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec, cTag, cInc]
    refine cCall_fullRec_ext hExTag ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.tag_has
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hpNs]; decide)]
    obtain ⟨Ro, hRo⟩ := sfCb_twoZoneExt_extract_obj hpSort (by fperm hm1)
    unfold LkHeapObj.atPtr at hRo
    refine ⟨oSort.hdr, _, by fperm hRo, ?_⟩
    rw [show oSort.hdr.tag.setWidth 32 = 3#32 by rw [hpTag]; decide, ite_eq_left rfl]
    refine cCall_fullRec_ext hExInc ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.inc_has
    refine lkTwoZoneExt_inc_step (by fperm hm1) (Or.inr (Or.inr ⟨oSort, hpSort⟩)) fun m2 hm2 => ?_
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg ?_)
    refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
    have he0 : lkSfTcErrToAdErr 0#32 = 0#32 := rfl
    have hfb : (if pSort = 0#64 ∧ lkSfTcErrToAdErr 0#32 = 0#32 then (7#32 : BitVec 32)
        else lkSfTcErrToAdErr 0#32) = 0#32 := by simp [hp0, he0]
    dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0, hfb]
    refine ⟨oldErr, _, by fperm hm2, fun m3 hm3 => ?_⟩
    have hEr := sfCb_erase_ins_eq ext (cap := cap) hExtN
    refine sfCb_free_tc_twoZoneExt
      (F := cell (t := i32) outErr 0#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F)
      htc0 h120 hfit (AllocMap.insert_self _ _ _)
      (by rw [hEr]; exact fun q c hq mF hmF => hExtFr 0#32 q c hq mF (by fperm hmF))
      (by fperm hm3) fun m4 hm4 => ?_
    rw [hEr] at hm4; exact hOkQ m4 (by fperm hm4)

/-- **Shared Real Compiled `lk_tc_is_def_eq(tc, pSort, pSort)` Core (`0` Mocks, Arbitrary
`Ψ, Γalg`, including `Γalg := False`!)**! -/
theorem sfCb_exec_isDefEq_refl_pset4 {Ψ Γalg}
    {rt st envP envVer hooks tc pSort pPsetBuf mrd fuel : BitVec 64}
    {safety : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (henv : envP ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hmrdPos : 0 < mrd.toNat) (hfuelPos : 0 < fuel.toNat)
    (htcH : LkHeapTcWf 16 H) (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hQDisj : UnivTcCicEnvWpMaps.LkBufDisjH H pPsetBuf) (hExtQ : ext pPsetBuf = some 128)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
         15#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F) m2 →
      Q (2#32, ()) m2)
    (hOkQ : ∀ (len' : BitVec 64) (esP' : List LkExprPairEntryVal) (H' : LkHeapMap) m2,
      (H' = H ∨ H' = (H.incAtN pSort 1).incAtN pSort 1) →
      esP'.length = 4 →
      (esP'.headD LkExprPairEntryVal.empty).a = 0#64 ∨
        (esP'.headD LkExprPairEntryVal.empty).a = pSort →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 len' ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ F) m2 →
      Q (1#32, ()) m2) :
    sfAssemblyFullEnv Ψ Γalg "lk_tc_is_def_eq" t3 [i32] (tc, pSort, pSort, ()) m Q
      (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hmemLk : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistO
  have hmemLn : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistO
  have hmemCore : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistO
  have hmemQk : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistO
  have hExSync : Extern.mk "lk_tc_sync_env" t1 [] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExPset : Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32] ∈
      lkTcFullRecMod.externs := by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  refine sfAssemblyFullEnv_of_fullRec Ψ Γalg (k := 4) (fn := lk_tc_is_def_eq)
    (lkTcFullRecMod_mem_core hmemLk) ?_
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq) hmemLk ?_
  dsimp only [lkTcCoreStepEnv, TypeChecker.EngineWpCore.lkTcIsDefEqSpec, cWrapExpB]
  refine ⟨st, _, by unfold lkTypeCheckerMem at hm; fperm hm, rt, _, by fperm hm, ?_⟩
  refine cCall_fullRec_fn (j := 3) (Nat.le_refl 3) (lkTcFullRecMod_mem_core hmemLn) ?_
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq) hmemLn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqSpec]
  refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_defEqExt hmemCore) ?_
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_core) hmemCore ?_
  dsimp only [lkTcDefEqExtStepEnv, leanTcIsDefEqCoreSpec, scopedRecDepthEnter, scopedRecDepthExit,
    mRd32]
  refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (fun h => h rfl)]
  refine ⟨0#64, mrd, fuel, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  have hltM : (0#64 : BitVec 64).ult mrd = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]; exact hmrdPos
  have hflNe : fuel ≠ 0#64 := fun h => by rw [h] at hfuelPos; exact Nat.lt_irrefl 0 hfuelPos
  rw [ite_eq_right (by rw [hltM]; decide), ite_eq_right hflNe]
  intro m1 hm1
  refine cCall_fullRec_ext hExSync ?_
  apply sfAssemblyCore_lift_ext hC.hLower.hSyncEnv
  dsimp only [lkTcSyncEnvSpec]
  refine ⟨st, envP, envVer, lkTcEnvVerTag envP envVer, _,
    by rw [ite_eq_right henv]; fperm hm1, ?_⟩
  rw [ite_eq_left rfl]
  refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemQk) ?_
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_quick_is_def_eq) hmemQk ?_
  change leanTcQuickIsDefEqSpec _ (rt, tc, pSort, pSort, ()) m1 _ (fun _ _ _ _ => False)
  dsimp only [leanTcQuickIsDefEqSpec]
  rw [ite_eq_left rfl]
  rw [ite_eq_right (by decide : (true : Bool) ≠ false),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 2#32)]
  dsimp only [mUpd64]
  refine ⟨1#64, _, by fperm hm1, fun m2 hm2 => ?_⟩
  have hsub0 : (1#64 : BitVec 64) - 1#64 = 0#64 := rfl
  rw [hsub0] at hm2
  have hm2Tc : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
        0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F) m2 := by
    unfold lkTypeCheckerMem; fperm hm2
  dsimp only [mTcStPool]
  refine ⟨st, _, by unfold lkTypeCheckerMem at hm2Tc; fperm hm2Tc,
    0#64, _, by fperm hm2Tc, ?_⟩
  refine cCall_fullRec_ext hExPset ?_
  apply sfAssemblyCore_lift_ext hC.hPsetInsRc
  dsimp only [lkExprPsetInsertRcLiveSpec]
  let Rest2 : Mem 64 → Prop :=
    lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
      0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
    cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
    cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F
  rcases sep_pure_l.mp (by dsimp only [Rest2]; fperm hm2Tc :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
         lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
         Rest2)) m2) with ⟨hDisjP, hm2Core⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm2Core :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       Rest2)) m2)
  have hwfM : LkMapHeapRcWf 16 w.live H w.addrs :=
    ⟨w.nd, w.domH, htcH, fun p o hp =>
      let hw := w.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs0 p o hp,
       hw.2.2.2.2.2.2⟩⟩
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ Rest2
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp (by
    dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW; dsimp only [Ftail]; fperm hmW :
    (MultiHeapInv rt w.regs w.live ⋆
     ((lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128) ⋆
      (lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs ⋆ Ftail))) m2)
  obtain ⟨mPs, mObj, hu1, hd1, hmPs, hmObj⟩ := sep_iff.mp hmR0
  have hRepack : ∀ regs' m', SameRegionsGeom w.regs regs' →
      (MultiHeapInv rt regs' w.live ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       Eq mObj) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       Rest2) m' := fun regs' m' hgeom hm' => by
    have h1 := sep_mono (fun _ hx => hx ▸ hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
    have hCore : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆
         lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
         lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
         Rest2)) m' :=
      lkZoneCore_pack { w with regs := regs' }
        (by dsimp only [LkZoneCoreData.mem, Ftail] at h1 ⊢; fperm h1)
    have hExt : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
         lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
         Rest2)) m' := sep_pure_l.mpr ⟨hDisjP, by fperm hCore⟩
    fperm hExt
  have hOomStep : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      Rest2) m' →
      mTcFailOom (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 2) tc
        (fun ec m'' =>
          ∃ e0 Re, (cell (t := i32) (tc + 72#64) e0 ⋆ Re) m'' ∧
            if e0 = 0#32 ∧ ec ≠ 0#32 then
              cCall0 (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 3) "lk_tc_set_err"
                [i64, i32, i64, i64, i64] (tc, ec, 0#64, 0#64, 0#64, ())
                (fun m3 => Q (2#32, ()) m3) m''
            else Q (2#32, ()) m'') m' := fun m' hm' => by
    refine sfCb_tc_set_err_oom
      (by dsimp only [Rest2] at hm'; unfold lkTypeCheckerMem at hm'; fperm hm')
      fun m3 hm3 => ?_
    refine ⟨15#32, _, by unfold lkKernelDiagMem at hm3; fperm hm3, ?_⟩
    rw [ite_eq_right (by decide)]
    exact hOomQ m3 (by unfold lkTypeCheckerMem; fperm hm3)
  refine ⟨16, H, fun _ => .sort .zero, .sort .zero, .sort .zero, w.regs, w.live, w.rm, w.addrs,
    pPsetBuf, 4#64, 0#64, List.replicate 4 LkExprPairEntryVal.empty, 128, Ftail, mObj, mR,
    hwfM, ⟨fun h => absurd h hQ0, fun h => by cases h⟩,
    fun _ => ⟨by simp, by decide, by simp [lkExprPsetCountUsed, LkExprPairEntryVal.empty],
      by decide, by decide, w.extra pPsetBuf 128 hExtQ, hQDisj⟩,
    sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩,
    by have h := sep_iff.mpr ⟨mPs, mObj, hu1, hd1, hmPs, rfl⟩; fperm h,
    hmObj, hLiveSort, hLiveSort,
    fun _ _ e he hne => by simp [LkExprPairEntryVal.empty] at he; subst he; exact absurd rfl hne,
    fun r regs' m' hr hgeom hm' => ?_,
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hIns => ?_⟩
  · have hm'R := hRepack regs' m' hgeom hm'
    rcases hr with rfl | rfl
    · simp only [show (0#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte, Bool.true_eq_false]
      exact hOkQ 0#64 (List.replicate 4 LkExprPairEntryVal.empty) H m' (Or.inl rfl) (by simp)
        (Or.inl rfl) (by dsimp only [Rest2] at hm'R; fperm hm'R)
    · rw [ite_eq_left rfl]; exact hOomStep m' hm'R
  · obtain ⟨⟨hgeom, _, _, _, _, _, _, hLv1, _, _, hNoReh, _, hMem1⟩, _⟩ := hIns
    obtain ⟨hL1, hE1, hC1, hEs1⟩ := hNoReh (by decide) (by decide)
    subst live1; subst entries1; subst cap1; subst es1
    have hAllocEq : allocCap1 = 128 := by
      rw [w.extra pPsetBuf 128 hExtQ] at hLv1; exact Option.some.inj hLv1.symm
    subst hAllocEq
    have hm1R := hRepack regs1 m1 hgeom (by fperm hMem1)
    refine ⟨by rw [ite_eq_left rfl]; exact hOomStep m1 hm1R, fun dst hdst _ => ?_⟩
    have hCanon : lkExprPsetCanonPair pSort pSort (lkDataHash (LkExpr.sort .zero).data)
        (lkDataHash (LkExpr.sort .zero).data) =
        (pSort, pSort, lkDataHash (LkExpr.sort .zero).data,
          lkDataHash (LkExpr.sort .zero).data) := by
      unfold lkExprPsetCanonPair; simp
    have hm1Unp := sep_mono (fun _ hx => hx ▸ hmObj) (by fperm hMem1 : (Eq mObj ⋆ _) m1)
    obtain ⟨hp0, hpns, oSort, hoSort⟩ : pSort ≠ 0#64 ∧ isTaggedScalar pSort = false ∧
        ∃ o, H pSort = some o := by
      rcases hLiveSort with ⟨_, ⟨h0, hns, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
      · exact ⟨h0, hns, o, ho⟩
      · cases hp
    have hDomInc : ∀ {Ha : LkHeapMap}, (∀ q, (∃ x, Ha q = some x) ↔ q ∈ w.addrs) →
        ∀ q, (∃ x, Ha.incAtN pSort 1 q = some x) ↔ q ∈ w.addrs := fun {Ha} hd q => by
      constructor
      · rintro ⟨x, hx⟩; apply (hd q).mp; unfold LkHeapMap.incAtN at hx
        cases hqS : Ha pSort with
        | none => rw [hqS] at hx; exact ⟨x, hx⟩
        | some oS =>
          rw [hqS] at hx; by_cases hqp : q = pSort
          · subst hqp; exact ⟨oS, hqS⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hx; exact ⟨x, hx⟩
      · intro hm; obtain ⟨x, hx⟩ := (hd q).mpr hm; unfold LkHeapMap.incAtN
        cases hqS : Ha pSort with
        | none => exact ⟨x, hx⟩
        | some oS =>
          by_cases hqp : q = pSort
          · subst q; exact ⟨{ oS with hdr := lkIncRcN oS.hdr 1 }, by simp [LkHeapMap.insert]⟩
          · exact ⟨x, by simp [LkHeapMap.insert, hqp, hx]⟩
    have hIncWf : ∀ {Ha : LkHeapMap} {q0 : BitVec 64} {o0 : LkHeapObj},
        (∀ q o, Ha q = some o ∨ LkHeapMap.empty q = some o →
          q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
          w.live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
          ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
            mpD ≠ 0#64 ∧ mpD ≠ q ∧ w.live mpD = some lcap) →
        Ha q0 = some o0 →
        ∀ q o, Ha.incAtN q0 1 q = some o ∨ LkHeapMap.empty q = some o →
          q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
          w.live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
          ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
            mpD ≠ 0#64 ∧ mpD ≠ q ∧ w.live mpD = some lcap := fun {Ha q0 o0} hwf hq0 q o hqo => by
      rcases hqo with hq | hq
      · unfold LkHeapMap.incAtN at hq; rw [hq0] at hq
        by_cases hqq : q = q0
        · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; have h0 := hwf q0 o0 (Or.inl hq0)
          have hrcNe : (lkIncRcN o0.hdr 1).rc ≠ 0#32 := by
            unfold lkIncRcN; split
            · exact h0.2.2.2.1
            · split
              · split
                · intro e; have := congrArg BitVec.toNat e
                  simp only [BitVec.toNat_ofNat] at this
                  rw [Nat.mod_eq_of_lt (by omega)] at this; omega
                · change lkRcStuckSt ≠ 0#32; decide
              · split
                · exact h0.2.2.2.1
                · split
                  · intro e; have := congrArg BitVec.toNat e
                    simp only [BitVec.toNat_ofNat] at this
                    have hlt : o0.hdr.rc.toNat - 1 < 2 ^ 32 := by have := o0.hdr.rc.isLt; omega
                    rw [Nat.mod_eq_of_lt hlt] at this
                    have hStPos : 0 < lkRcSticky.toNat := by decide
                    omega
                  · change lkRcSticky ≠ 0#32; decide
          have hTagEq : (lkIncRcN o0.hdr 1).tag = o0.hdr.tag ∧
              (lkIncRcN o0.hdr 1).other = o0.hdr.other := by
            unfold lkIncRcN
            split
            · exact ⟨rfl, rfl⟩
            · split
              · split <;> exact ⟨rfl, rfl⟩
              · split
                · exact ⟨rfl, rfl⟩
                · split <;> exact ⟨rfl, rfl⟩
          have hPayWf' : o0.pay.Wf (lkIncRcN o0.hdr 1) o0.cap := by
            have hw := h0.2.2.2.2.2.1
            cases hp : o0.pay <;>
              simp [LkObjPayload.Wf, hp, hTagEq.1, hTagEq.2] at hw ⊢ <;> exact hw
          exact ⟨h0.1, h0.2.1, h0.2.2.1, hrcNe, h0.2.2.2.2.1, hPayWf', h0.2.2.2.2.2.2⟩
        · simp only [LkHeapMap.insert, hqq, ↓reduceIte] at hq; exact hwf q o (Or.inl hq)
      · cases hq
    rw [hCanon]; dsimp only [lkCps]
    refine sfCb_inc_heapObjs_step w.nd w.domH hp0 hpns hoSort (by fperm hm1Unp) fun m3 hm3 => ?_
    refine ⟨_, by fperm hm3, ?_⟩
    have hoSort2 : (H.incAtN pSort 1) pSort = some { oSort with hdr := lkIncRcN oSort.hdr 1 } := by
      unfold LkHeapMap.incAtN; rw [hoSort]; simp [LkHeapMap.insert]
    refine sfCb_inc_heapObjs_step w.nd (hDomInc w.domH) hp0 hpns hoSort2 (by fperm hm3)
      fun m4 hm4 => ?_
    refine ⟨_, by fperm hm4, fun m5 hm5 => ?_⟩
    simp only [show (1#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte, Bool.true_eq_false]
    let H2 := (H.incAtN pSort 1).incAtN pSort 1
    have hdom2 := hDomInc (hDomInc w.domH)
    have hwf2 := hIncWf (hIncWf w.objWf hoSort) hoSort2
    have hliveDom2 : ∀ p, (∃ c, w.live p = some c) ↔
        p ∈ w.addrs ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < w.rm.delCap ∧ p = w.rm.delStack) ∨
        (∃ c, ext p = some c) ∨
        (∃ q o lcap, (H2 q = some o ∨ LkHeapMap.empty q = some o) ∧
          o.pay.mpzBuf? = some (p, lcap)) := fun p => by
      rw [w.liveDom p]; constructor
      · rintro (h | h | h | h | ⟨p0, o0, lcap, ho, hmp⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases ho with ho | ho
          · obtain ⟨o0', ho0'⟩ := (hdom2 p0).mpr ((w.domH p0).mp ⟨o0, ho⟩)
            have hpEq : o0'.pay = o0.pay := by
              unfold LkHeapMap.incAtN at ho0'
              by_cases h1 : p0 = pSort
              · subst p0; rw [hoSort] at ho; injection ho with e; subst e
                rw [hoSort] at ho0'; simp only [LkHeapMap.insert, ↓reduceIte] at ho0'
                injection ho0' with e2; rw [← e2]
              · rw [hoSort] at ho0'; simp only [LkHeapMap.insert, h1, ↓reduceIte] at ho0'
                rw [ho] at ho0'; injection ho0' with e2; rw [← e2]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p0, o0', lcap, Or.inl ho0', hpEq ▸ hmp⟩)))
          · cases ho
      · rintro (h | h | h | h | ⟨p0, o0, lcap, ho, hmp⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases ho with ho | ho
          · obtain ⟨o0', ho0'⟩ := (w.domH p0).mpr ((hdom2 p0).mp ⟨o0, ho⟩)
            have hpEq : o0.pay = o0'.pay := by
              dsimp only [H2] at ho; unfold LkHeapMap.incAtN at ho
              by_cases h1 : p0 = pSort
              · subst p0; rw [hoSort] at ho0'; injection ho0' with e; subst e
                rw [hoSort] at ho; simp only [LkHeapMap.insert, ↓reduceIte] at ho
                injection ho with e2; rw [← e2]
              · rw [hoSort] at ho; simp only [LkHeapMap.insert, h1, ↓reduceIte] at ho
                rw [ho0'] at ho; injection ho with e2; rw [← e2]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p0, o0', lcap, Or.inl ho0', hpEq ▸ hmp⟩)))
          · cases ho
    let esP' := (List.replicate 4 LkExprPairEntryVal.empty).set dst
      ⟨pSort, pSort, lkDataHash (LkExpr.sort .zero).data, lkDataHash (LkExpr.sort .zero).data, 1#64⟩
    have hHead : (esP'.headD LkExprPairEntryVal.empty).a = 0#64 ∨
        (esP'.headD LkExprPairEntryVal.empty).a = pSort := by
      cases dst with | zero => exact Or.inr rfl | succ _ => exact Or.inl rfl
    have hm5Ext : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 1#64 ⋆
        lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ Rest2) m5 := by
      have hCore : (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆
           lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 1#64 ⋆
           lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ Rest2)) m5 :=
        lkZoneCore_pack
          ⟨regs1, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes, w.nd, w.qnd,
            fun _ => Or.inr rfl, hdom2, w.domQ, w.delLen, w.delLe, w.hMinCap, w.liveObjs,
            w.cap0, w.capPos, w.extra, hwf2, hliveDom2⟩
          (by dsimp only [LkZoneCoreData.mem, Ftail] at hm5 ⊢; dsimp only [H2, esP']; fperm hm5)
      have hExt : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          (lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 1#64 ⋆
           lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ Rest2)) m5 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore⟩
      fperm hExt
    refine hOkQ 1#64 esP' H2 m5 (Or.inr rfl) (by simp [esP']) hHead
      (by dsimp only [Rest2] at hm5Ext; fperm hm5Ext)

/-- **Real Compiled `lk_sf_ad_is_def_eq` Execution on `(pSort, pSort)` (`0` Mocks, Arbitrary
`ro, Ψ, Γalg`, including `Γalg := False`!)**! -/
theorem sfCb_exec_ad_is_def_eq_refl {ro Ψ Γalg}
    {rt st envP envVer ctx hooks mrd fuel pSort pPsetBuf outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hout0 : outErr ≠ 0#64)
    (hQ0 : pPsetBuf ≠ 0#64) (hmrdPos : 0 < (if mrd = 0#64 then 4096#64 else mrd).toNat)
    (hfuelPos : 0 < (if fuel = 0#64 then 100000000#64 else fuel).toNat)
    (htcH : LkHeapTcWf 16 H) (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hQDisj : UnivTcCicEnvWpMaps.LkBufDisjH H pPsetBuf) (hExtQ : ext pPsetBuf = some 128)
    (hExtFr : ∀ (errW : BitVec 32) (len' : BitVec 64) (esP' : List LkExprPairEntryVal),
      esP'.length = 4 →
      LkExtFramed ext
        (cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 len' ⋆
         lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell (t := i32) outErr oldErr ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell (t := i32) outErr 15#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F) m2 →
      Q (0#32, ()) m2)
    (hOkQ : ∀ (len' : BitVec 64) (esP' : List LkExprPairEntryVal) (H' : LkHeapMap) m4,
      (H' = H ∨ H' = (H.incAtN pSort 1).incAtN pSort 1) →
      esP'.length = 4 →
      (esP'.headD LkExprPairEntryVal.empty).a = 0#64 ∨
        (esP'.headD LkExprPairEntryVal.empty).a = pSort →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell (t := i32) outErr 0#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 len' ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ F) m4 →
      Q (1#32, ()) m4) :
    sfCbFullEnv ro Ψ Γalg "lk_sf_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
      (ctx, envP, safety, pSort, pSort, outErr, ()) m Q X := by
  apply (sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg).2.2.2.2
  dsimp only [lkSfAdIsDefEqSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hm) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
    exact ⟨oldErr, _, by fperm hm1, fun m2 hm2 => hOomQ m2 (by fperm hm2)⟩
  · rw [ite_eq_right htc0]
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext (cap := cap) hExtN
    have hExtQ' : (ext.insert tc cap) pPsetBuf = some 128 := by
      have hne : pPsetBuf ≠ tc := fun h => by rw [← h, hExtQ] at hExtN; cases hExtN
      simp [AllocMap.insert, hne, hExtQ]
    refine sfCb_exec_isDefEq_refl_pset4 henv hQ0 hmrdPos hfuelPos htcH hcs0 hLiveSort hQDisj
      hExtQ' (by fperm hm1) (fun m2 hm2 => ?_) (fun len' esP' H' m2 hHeq hlP hHd hm2 => ?_)
    · rw [ite_eq_left rfl]
      refine ⟨15#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
      dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
      have h15 : (if lkSfTcErrToAdErr 15#32 = 0#32 then (13#32 : BitVec 32)
          else lkSfTcErrToAdErr 15#32) = 15#32 := by decide
      rw [h15]
      refine ⟨oldErr, _, by fperm hm2, fun m3 hm3 => ?_⟩
      refine sfCb_free_tc_twoZoneExt
        (F := cell (t := i32) outErr 15#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
          lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by rw [hEr]; exact fun q c hq mF hmF =>
          hExtFr 15#32 0#64 _ List.length_replicate q c hq mF (by fperm hmF))
        (by fperm hm3) fun m4 hm4 => ?_
      rw [hEr] at hm4; exact hOomQ m4 (by fperm hm4)
    · rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32)]
      dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
      refine ⟨oldErr, _, by fperm hm2, fun m3 hm3 => ?_⟩
      refine sfCb_free_tc_twoZoneExt
        (F := cell (t := i32) outErr 0#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 len' ⋆
          lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ F)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by rw [hEr]; exact fun q c hq mF hmF => hExtFr 0#32 len' esP' hlP q c hq mF (by fperm hmF))
        (by fperm hm3) fun m4 hm4 => ?_
      rw [hEr] at hm4; rw [ite_eq_left rfl]
      exact hOkQ len' esP' H' m4 hHeq hlP hHd (by fperm hm4)

/-- **Real Compiled `SF-3b` `lk_sf_ind_is_def_eq` Execution on `(pSort, pSort)` (`0` Mocks,
Arbitrary `ro, Ψ, Γalg`, including `Γalg := False`!)**! -/
theorem sfCb_exec_ind_is_def_eq_refl {ro Ψ Γalg}
    {rt st envP envVer ctx hooks mrd fuel pSort pPsetBuf : BitVec 64}
    {safety le pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64)
    (hQ0 : pPsetBuf ≠ 0#64) (hmrdPos : 0 < (if mrd = 0#64 then 4096#64 else mrd).toNat)
    (hfuelPos : 0 < (if fuel = 0#64 then 100000000#64 else fuel).toNat)
    (htcH : LkHeapTcWf 16 H) (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hQDisj : UnivTcCicEnvWpMaps.LkBufDisjH H pPsetBuf) (hExtQ : ext pPsetBuf = some 128)
    (hExtFr : ∀ (leW : BitVec 32) (len' : BitVec 64) (esP' : List LkExprPairEntryVal),
      esP'.length = 4 →
      LkExtFramed ext
        (lkSfCtxMem ctx st hooks mrd fuel leW pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 len' ⋆
         lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F) m)
    (hQ : ∀ (res leW : BitVec 32) (len' : BitVec 64) (esP' : List LkExprPairEntryVal)
        (H' : LkHeapMap) m4,
      (res = 1#32 ∨ res = 2#32) → (H' = H ∨ H' = (H.incAtN pSort 1).incAtN pSort 1) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       lkSfCtxMem ctx st hooks mrd fuel leW pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 len' ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ F) m4 →
      Q (res, ()) m4) :
    sfCbFullEnv ro Ψ Γalg "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
      (ctx, envP, 0#64, safety, pSort, pSort, ()) m Q X := by
  apply (sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg).1
  dsimp only [lkSfIndIsDefEqSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hm) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right hctx]
    exact ⟨le, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun m2 hm2 =>
      hQ 2#32 15#32 0#64 (List.replicate 4 LkExprPairEntryVal.empty) H m2 (Or.inr rfl) (Or.inl rfl)
        (by unfold lkSfCtxMem; fperm hm2)⟩
  · rw [ite_eq_right htc0]
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext (cap := cap) hExtN
    have hExtQ' : (ext.insert tc cap) pPsetBuf = some 128 := by
      have hne : pPsetBuf ≠ tc := fun h => by rw [← h, hExtQ] at hExtN; cases hExtN
      simp [AllocMap.insert, hne, hExtQ]
    refine sfCb_exec_isDefEq_refl_pset4 henv hQ0 hmrdPos hfuelPos htcH hcs0 hLiveSort hQDisj
      hExtQ' (by fperm hm1) (fun m2 hm2 => ?_) (fun len' esP' H' m2 hHeq hlP _ hm2 => ?_)
    · refine ⟨15#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
      rw [ite_eq_left (by decide)]
      refine ⟨le, _, by unfold lkSfCtxMem at hm2; fperm hm2, ?_⟩
      rw [ite_eq_left (Or.inl (by decide))]
      intro m3 hm3
      refine sfCb_free_tc_twoZoneExt
        (F := lkSfCtxMem ctx st hooks mrd fuel (lkSfTcErrToAdErr 15#32) pad ⋆
          cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 0#64 ⋆
          lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ F)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by rw [hEr]; exact fun q c hq mF hmF =>
          hExtFr _ 0#64 _ List.length_replicate q c hq mF (by fperm hmF))
        (by unfold lkSfCtxMem; fperm hm3)
        fun m4 hm4 => by
          rw [hEr] at hm4; exact hQ 2#32 _ 0#64 _ H m4 (Or.inr rfl) (Or.inl rfl) (by fperm hm4)
    · refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
      rw [ite_eq_right (fun h => h rfl)]
      refine sfCb_free_tc_twoZoneExt
        (F := lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprPsetHdrMem (st + 160#64) pPsetBuf 4#64 len' ⋆
          lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ F)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by rw [hEr]; exact fun q c hq mF hmF => hExtFr le len' esP' hlP q c hq mF (by fperm hmF))
        (by fperm hm2) fun m4 hm4 => by
          rw [hEr] at hm4; exact hQ 1#32 le len' esP' H' m4 (Or.inl rfl) hHeq (by fperm hm4)

/-- Heap well-formedness preservation after allocating `su = succ 0` and `tOk = Sort (succ 0)`. -/
theorem sfCb_sort0_htcH2 {H : LkHeapMap} {su tOk : BitVec 64} {capS capT : Nat}
    (htcH : LkHeapTcWf 16 H) (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hHsuN : H su = none) (hHtN : H tOk = none) (htNeSu : tOk ≠ su) :
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oT : LkHeapObj :=
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
    let H2 := (H.insert su oS).insert tOk oT
    (H ⊆_heap H2) ∧ LkHeapTcWf 16 H2 := by
  let oS : LkHeapObj :=
    ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
  let oT : LkHeapObj :=
    ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
  let H1 := H.insert su oS
  let H2 := H1.insert tOk oT
  have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
  have hH2su : H2 su = some oS := by simp [H2, H1, LkHeapMap.insert, Ne.symm htNeSu]
  have hLeH2 : H ⊆_heap H2 := fun q oq _ hq => by
    have h1 : q ≠ su := fun h => by rw [h, hHsuN] at hq; cases hq
    have h2 : q ≠ tOk := fun h => by rw [h, hHtN] at hq; cases hq
    exact ⟨oq, by simp [H2, H1, LkHeapMap.insert, h1, h2, hq], rfl, rfl, rfl, rfl⟩
  have hndH2 : LkHeapNoDanglingH H2 := fun q o hq c hc => by
    by_cases hqt : q = tOk
    · subst q; rw [hH2t] at hq; injection hq with e; subst e
      simp only [oT, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inr ⟨oS, hH2su⟩)
    · by_cases hqs : q = su
      · subst q; rw [hH2su] at hq; injection hq with e; subst e
        simp only [oS, LkObjPayload.children, List.mem_singleton] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      · simp only [H2, H1, LkHeapMap.insert, hqt, hqs, ↓reduceIte] at hq
        rcases htcH.2.1 q o hq c hc with h0 | hsc | ⟨oc, hoc⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨oc', hoc', _⟩ := hLeH2 c oc trivial hoc
          exact Or.inr (Or.inr ⟨oc', hoc'⟩)
  refine ⟨hLeH2, fun q o a s d ls c hq hpy => ?_, hndH2, fun q e he => ?_⟩
  · by_cases hqt : q = tOk
    · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; cases hpy
    · by_cases hqs : q = su
      · subst q; simp only [LkHeapMap.insert, hqt, ↓reduceIte, Option.some.injEq] at hq
        subst hq; cases hpy
      · simp only [LkHeapMap.insert, hqt, hqs, ↓reduceIte] at hq
        exact htcH.1 q o a s d ls c hq hpy
  · have hgo : ∀ (e : LkExpr) (q : BitVec 64), LiveExprIn H2 q e →
        lkMDataDepth e ≤ 16 ∧ LkExprEmptyMData e := by
      intro e; induction e with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
        intro _ _; exact ⟨Nat.zero_le _, trivial⟩
      | app _ _ ihf iha =>
        intro _ ⟨fp, ap, _, hf, ha⟩
        exact ⟨Nat.zero_le _, ⟨(ihf fp hf).2, (iha ap ha).2⟩⟩
      | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
        intro _ ⟨_, dp, bp, _, _, hd, hb⟩
        exact ⟨Nat.zero_le _, ⟨(ihd dp hd).2, (ihb bp hb).2⟩⟩
      | letE _ _ _ _ _ iht ihv ihb =>
        intro _ ⟨_, tp, vp, bp, _, _, ht', hv', hb'⟩
        exact ⟨Nat.zero_le _, ⟨(iht tp ht').2, (ihv vp hv').2, (ihb bp hb').2⟩⟩
      | proj _ _ _ ih =>
        intro _ ⟨_, _, ep, _, _, _, he'⟩
        exact ⟨Nat.zero_le _, (ih ep he').2⟩
      | mdata _ _ _ =>
        intro q ⟨_, _, hc, _, _⟩; exfalso
        rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩
        · by_cases hqt : q = tOk
          · subst q; rw [hH2t] at ho; injection ho with e; subst e
            simp [oT, lkMkCtorHdr] at htag
          · by_cases hqs : q = su
            · subst q; rw [hH2su] at ho; injection ho with e; subst e
              simp [oS, lkMkCtorHdr] at htag
            · simp only [H2, H1, LkHeapMap.insert, hqt, hqs, ↓reduceIte] at ho
              exact hNoMData q o ho (by apply BitVec.eq_of_toNat_eq; simpa [lkExprTag] using htag)
        · cases hp
    exact hgo e q he

/-- Shared real compiled `lean__tc_infer_type_core(rt, tc, pSort, io)` step on `Sort .zero` up to
cache insertion (`0` Mocks, Arbitrary `Ψ, Γalg`, including `Γalg := False`!). -/
theorem sfCb_infer_sort0_step1 {Ψ Γalg} {io : Bool}
    {rt st envP envVer hooks tc lpV mrd fuel pSort : BitVec 64}
    {entries cap : BitVec 64} {es : List LkExprMapEntryVal} {allocCap : Nat}
    {safety : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {oSort : LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpE}
    (hrt0 : rt ≠ 0#64) (henv : envP ≠ 0#64) (hmrdPos : 0 < mrd.toNat) (hfuelPos : 0 < fuel.toNat)
    (hLpIf : io = false → lpV = 1#64)
    (htcH : LkHeapTcWf 16 H) (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hpSort : H pSort = some oSort) (hpNs : isTaggedScalar pSort = false)
    (hpHdr : oSort.hdr.tag = 3#8 ∧ oSort.hdr.other = 1#8)
    (hpPay : oSort.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data))
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hCapEs : cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59)
    (hEs0 : ∀ e ∈ es, e.state = 0#32)
    (hFrTc : LkExtFramed ext
      (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) entries cap 0#64 ⋆
       lkExprMapBufFoot entries cap es allocCap ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) entries cap 0#64 ⋆
       lkExprMapBufFoot entries cap es allocCap ⋆ F)) m)
    (hErrQ : ∀ (errC : BitVec 32) (dn : BitVec 64) (H' : LkHeapMap) mE,
      errC ≠ 0#32 →
      (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧ H' = H) ∨
       (∃ oU, H dn = some oU ∧ H' = H.incAtN dn 1 ∧ 0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 0#64 mrd (fuel - 1#64)
          errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) entries cap 0#64 ⋆
        lkExprMapBufFoot entries cap es allocCap ⋆ F)) mE →
      Q (false, 0#64, errC, ()) mE)
    (hErrOomQ : ∀ (mE : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 0#64 mrd (fuel - 1#64)
          15#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) entries cap 0#64 ⋆
        lkExprMapBufFoot entries cap es allocCap ⋆ F)) mE →
      Q (false, 0#64, 15#32, ()) mE)
    (hAfterMk : ∀ (su tOk : BitVec 64) (capS capT : Nat) m7,
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H2 := (H.insert su oS).insert tOk oT
      su ≠ 0#64 → isTaggedScalar su = false → su ≠ 1#64 → H su = none →
      tOk ≠ 0#64 → isTaggedScalar tOk = false → tOk ≠ su → H tOk = none →
      LkObjCsSzWf oS → LkObjCsSzWf oT →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) entries cap 0#64 ⋆
        lkExprMapBufFoot entries cap es allocCap ⋆ F)) m7 →
      cCall1 (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) "lk_expr_map_insert"
        [i64, i64, i64, i64, i64] i32
        (rt, 0#64, if io = true then st + 64#64 else st + 40#64, pSort, tOk, ())
        (fun ins m5 =>
          if ins = 2#32 then
            mTcFailOom (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) tc
              (fun ec => cDec (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) rt tOk
                (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
          else scopedRecDepthExit tc (fun m'' => Q (true, tOk, 0#32, ()) m'') m5) m7) :
    lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg) 1 "lean__tc_infer_type_core"
      [i64, i64, i64, Ty.bool] tExpE (rt, tc, pSort, io, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hmemInf : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistO
  have hExLoose : Extern.mk "lk_expr_has_loose_bvars" t1 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExSync : Extern.mk "lk_tc_sync_env" t1 [] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExFind : Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] t1 ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExTag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExGet : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExChk : Extern.mk "lk_tc_check_level" t2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExInc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExSucc : Extern.mk "lk_level_mk_succ" t2 t1 ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExSort : Extern.mk "lk_expr_mk_sort" t2 t1 ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistO
  have hSuccD : Core.ProofsNameLevelCtors.lkLevelSuccData LkLevel.zero.data =
      (LkLevel.succ .zero).data := by decide
  have hSortD : Core.ProofsExprCtors.lkExprSortData (LkLevel.succ .zero).data =
      (LkExpr.sort (.succ .zero)).data := by decide
  let cacheP := if io = true then st + 64#64 else st + 40#64
  let TailBase : Mem 64 → Prop :=
    cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
    cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
    lkExprMapHdrMem cacheP entries cap 0#64 ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ F
  let TcTail1 : Mem 64 → Prop :=
    lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
      0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆ TailBase
  have hFrTc1 : LkExtFramed ext TcTail1 := fun q c hq mF hmF =>
    hFrTc q c hq mF (by dsimp only [TcTail1, TailBase, cacheP] at hmF; fperm hmF)
  obtain ⟨Ro0, hRo0⟩ := sfCb_twoZoneExt_extract_obj hpSort hm
  unfold LkHeapObj.atPtr at hRo0; rw [hpPay] at hRo0; unfold LkObjPayload.atPtr at hRo0
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil] at hRo0
  have hOff16 : pSort + 8#64 + (oSort.hdr.other.setWidth 64 <<< 3) = pSort + 16#64 := by
    rw [hpHdr.2, BitVec.add_assoc]; rfl
  have hRo0C : (LeanObjHdr.bytesRep.atPtr pSort oSort.hdr ⋆
      cell64 (pSort + 16#64) (LkExpr.sort .zero).data ⋆
      (cell64 (pSort + 8#64) 1#64 ⋆
       region (pSort + BitVec.ofNat 64 (8 + (0 + 1) * 8 +
         (scalarToBytes i64 (LkExpr.sort .zero).data).length))
         (oSort.cap - (8 + (0 + 1) * 8 +
           (scalarToBytes i64 (LkExpr.sort .zero).data).length)) ⋆ Ro0)) m := by
    have h16 : pSort + BitVec.ofNat 64 (8 + (0 + 1) * 8) = pSort + 16#64 := rfl
    rw [h16] at hRo0
    change (LeanObjHdr.bytesRep.atPtr pSort oSort.hdr ⋆
      (cell64 (pSort + 8#64) 1#64 ⋆
        cell64 (pSort + 16#64) (LkExpr.sort .zero).data ⋆ _) ⋆ Ro0) m at hRo0
    fperm hRo0
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_type_core) hmemInf ?_
  change leanTcInferTypeCoreSpec _ (rt, tc, pSort, io, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInferTypeCoreSpec]
  refine cCall_fullRec_ext hExLoose ?_
  apply sfAssemblyCore_lift_ext hC.hRtCore.hasLooseBvars_has
  dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
  refine ⟨oSort.hdr, (LkExpr.sort .zero).data, _, by rw [hOff16]; exact hRo0C, ?_⟩
  have hlb0 : (if lkDataLooseBVarRange (LkExpr.sort .zero).data ≠ 0 then (1#32 : BitVec 32)
      else 0#32) = 0#32 := by decide
  rw [hlb0, ite_eq_right (fun h => h rfl)]
  dsimp only [scopedRecDepthEnter, mRd32]
  refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (fun h => h rfl)]
  refine ⟨0#64, mrd, fuel, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  have hltM : (0#64 : BitVec 64).ult mrd = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]; exact hmrdPos
  have hflNe : fuel ≠ 0#64 := fun h => by rw [h] at hfuelPos; exact Nat.lt_irrefl 0 hfuelPos
  rw [ite_eq_right (by rw [hltM]; decide), ite_eq_right hflNe]
  intro m3 hm3
  have hm3Tc : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ TcTail1) m3 := by
    dsimp only [TcTail1, TailBase, cacheP]; unfold lkTypeCheckerMem; fperm hm3
  refine cCall_fullRec_ext hExSync ?_
  apply sfAssemblyCore_lift_ext hC.hLower.hSyncEnv
  dsimp only [lkTcSyncEnvSpec]
  refine ⟨st, envP, envVer, lkTcEnvVerTag envP envVer, _,
    by rw [ite_eq_right henv]; dsimp only [TcTail1, TailBase] at hm3Tc
       unfold lkTypeCheckerMem at hm3Tc; fperm hm3Tc, ?_⟩
  rw [ite_eq_left rfl]
  dsimp only [mTcStPool]
  refine ⟨st, _, by dsimp only [TcTail1] at hm3Tc; unfold lkTypeCheckerMem at hm3Tc; fperm hm3Tc,
    0#64, _, by dsimp only [TcTail1, TailBase] at hm3Tc; fperm hm3Tc, ?_⟩
  dsimp only [leanTcInferCoreCache]
  have hExitOom : ∀ {mE : Mem 64},
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
          15#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆ TailBase)) mE →
      scopedRecDepthExit tc (fun m'' => Q (false, 0#64, 15#32, ()) m'') mE := fun hmE => by
    dsimp only [scopedRecDepthExit, mUpd64]
    refine ⟨1#64, _, by unfold lkTypeCheckerMem at hmE; fperm hmE, fun mE1 hmE1 => ?_⟩
    rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from rfl] at hmE1
    exact hErrOomQ mE1
      (by dsimp only [TailBase, cacheP] at hmE1; unfold lkTypeCheckerMem; fperm hmE1)
  have hExitDiag : ∀ {errC : BitVec 32} {dn : BitVec 64} {H' : LkHeapMap} {mE : Mem 64},
      errC ≠ 0#32 →
      (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧ H' = H) ∨
       (∃ oU, H dn = some oU ∧ H' = H.incAtN dn 1 ∧ 0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
          errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆ TailBase)) mE →
      scopedRecDepthExit tc (fun m'' => Q (false, 0#64, errC, ()) m'') mE :=
    fun {errC dn _ _} hec hdn hmE => by
      dsimp only [scopedRecDepthExit, mUpd64]
      refine ⟨1#64, _, by unfold lkTypeCheckerMem at hmE; fperm hmE, fun mE1 hmE1 => ?_⟩
      rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from rfl] at hmE1
      exact hErrQ errC dn _ mE1 hec hdn
        (by dsimp only [TailBase, cacheP] at hmE1; unfold lkTypeCheckerMem; fperm hmE1)
  refine cCall_fullRec_ext hExFind ?_
  apply sfAssemblyCore_lift_ext hC.hMapFindRc
  dsimp only [lkExprMapFindRcLiveSpec]
  rcases sep_pure_l.mp hm3Tc with ⟨hDisjP, hm3Core⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm3Core :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ TcTail1)) m3)
  have hwfM : LkMapHeapRcWf 16 w.live H w.addrs :=
    ⟨w.nd, w.domH, htcH, fun p o hp =>
      let hw := w.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs0 p o hp,
       hw.2.2.2.2.2.2⟩⟩
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem, TcTail1, TailBase] at hmW; fperm hmW :
    (MultiHeapInv rt w.regs w.live ⋆
     (lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs ⋆
      lkExprMapHdrMem cacheP entries cap 0#64 ⋆ lkExprMapBufFoot entries cap es allocCap ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F))) m3)
  refine ⟨16, H, fun _ => .sort .zero, .sort .zero, w.regs, w.live, w.rm, w.addrs,
    entries, cap, 0#64, es, allocCap, _, mR, hwfM,
    sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩, by dsimp only [cacheP] at hmR0 ⊢; exact hmR0,
    hLiveSort,
    fun hc he => ⟨(hCapEs hc he).1, (hCapEs hc he).2, fun e hme hst => absurd (hEs0 e hme) hst⟩,
    fun hit regs' m4 _ hm4 hhit => ?_⟩
  have hm4Tc : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ TcTail1) m4 := by
    have h1 := sep_mono (fun _ hx => hx ▸ hmR0) (by fperm hm4 : (Eq mR ⋆ _) m4)
    have hCore : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ TcTail1)) m4 :=
      lkZoneCore_pack { w with regs := regs' }
        (by dsimp only [LkZoneCoreData.mem, TcTail1, TailBase] at h1 ⊢; fperm h1)
    exact sep_pure_l.mpr ⟨hDisjP, by fperm hCore⟩
  rcases hhit with rfl | rfl | ⟨ent, hent, hstE, _⟩
  · rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 2#64), ite_eq_right (fun h => h rfl)]
    dsimp only [cTag, cGet, cInc, cDec, mAdoptExpr]
    obtain ⟨Ro4, hRo4⟩ := sfCb_twoZoneExt_extract_obj hpSort hm4Tc
    unfold LkHeapObj.atPtr at hRo4
    refine cCall_fullRec_ext hExTag ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.tag_has
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hpNs]; decide)]
    refine ⟨oSort.hdr, _, by fperm hRo4, ?_⟩
    rw [show oSort.hdr.tag.setWidth 32 = 3#32 by rw [hpHdr.1]; decide]
    simp only [show (3#32 : BitVec 32) ≠ 9#32 by decide, show (3#32 : BitVec 32) ≠ 10#32 by decide,
      show (3#32 : BitVec 32) ≠ 11#32 by decide, show (3#32 : BitVec 32) ≠ 1#32 by decide,
      show ¬ ((3#32 : BitVec 32) = 2#32 ∨ (3#32 : BitVec 32) = 0#32) by decide, ↓reduceIte]
    refine cCall_fullRec_ext hExGet ?_
    apply sfAssemblyCore_lift_ext hC.hLower.hCtorGet
    dsimp only [lkCtorGetSpec]
    rw [hpPay] at hRo4; unfold LkObjPayload.atPtr at hRo4
    simp only [array64_cons, array64_nil, sep_emp] at hRo4
    refine ⟨1#64, _, by rw [show pSort + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) =
      pSort + 8#64 by simp]; fperm hRo4, ?_⟩
    let E0 := lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0
    have hMkSort : ∀ m5, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ TcTail1) m5 →
        cCall0 E0 "lk_inc" t1 (1#64, ())
          (cCall1 E0 "lk_level_mk_succ" t2 i64 (rt, 1#64, ())
            (fun su m6 =>
              if su = 0#64 then
                mTcFailOom E0 tc (fun ec => cCall1 E0 "lk_dec" t2 i32 (rt, 1#64, ())
                  (fun _ => scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m6
              else cCall1 E0 "lk_expr_mk_sort" t2 i64 (rt, su, ()) (fun tRaw m7 =>
                if tRaw = 0#64 then
                  mTcFailOom E0 tc (fun ec => cCall1 E0 "lk_dec" t2 i32 (rt, 1#64, ())
                    (fun _ => cCall1 E0 "lk_dec" t2 i32 (rt, 1#64, ())
                      (fun _ => scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')))) m7
                else cCall1 E0 "lk_dec" t2 i32 (rt, 1#64, ())
                  (fun _ => cCall1 E0 "lk_dec" t2 i32 (rt, 1#64, ())
                    (fun _ => cCall1 E0 "lk_expr_map_insert" [i64, i64, i64, i64, i64] i32
                      (rt, 0#64, cacheP, pSort, tRaw, ()) (fun ins m8 =>
                        if ins = 2#32 then
                          mTcFailOom E0 tc (fun ec => cCall1 E0 "lk_dec" t2 i32 (rt, tRaw, ())
                            (fun _ => scopedRecDepthExit tc
                              (fun m'' => Q (false, 0#64, ec, ()) m''))) m8
                        else scopedRecDepthExit tc (fun m'' => Q (true, tRaw, 0#32, ()) m'') m8)))
                    m7) m6)) m5 := by
      intro m5 hm5Tc
      refine cCall_fullRec_ext hExInc (sfCb_has_inc_one Ψ Γalg ?_)
      refine cCall_fullRec_ext hExSucc ?_
      apply sfAssemblyCore_lift_ext hC.hLvlMkSuccExt
      dsimp only [lkLevelMkSuccExtSpec]
      refine ⟨LkLevel.zero.data,
        by dsimp only [lkLevelDataAt]; rw [ite_eq_left (by decide)]; rfl, ?_⟩
      rw [ite_eq_right (by decide)]
      obtain ⟨regsS, liveS, rmS, RS, hmS, _, hKeepS, hInsS⟩ := lkTwoZoneExt_unpack_mh hm5Tc
      refine ⟨regsS, liveS, rmS, RS, hmS, fun m5o _ hm5o => ?_, fun su m6 hsu => ?_⟩
      · have hm5oTc := hKeepS regsS m5o ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm5o
        left; right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
        rw [ite_eq_left rfl]
        refine sfCb_tc_set_err_oom
          (by dsimp only [TcTail1] at hm5oTc; unfold lkTypeCheckerMem at hm5oTc; fperm hm5oTc)
          fun m5e hm5e => cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg
            (hExitOom (by unfold lkTypeCheckerMem; fperm hm5e)))
      · rcases hsu with ⟨regsS', capS, hgeomS, hsu0, hsuAl, hsuNs, h24S, hcapSEq, hliveSN, hm6⟩
        have hCapSLt : capS ≤ 2 ^ 64 := by rw [hcapSEq]; decide
        obtain ⟨hHsuN, hCsS, hm6Ext⟩ := sfCb_twoZoneExt_alloc_ctor1_u64 (tag := 1) (by decide)
          h24S hCapSLt hInsS hgeomS hsu0 hsuAl hsuNs hliveSN hm6
        rw [hSuccD] at hCsS hm6Ext
        rw [ite_eq_right hsu0]
        let oS : LkHeapObj :=
          ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
        let H1 := H.insert su oS
        have hH1su : H1 su = some oS := by simp [H1, LkHeapMap.insert]
        obtain ⟨Rsu, hRsu⟩ := sfCb_twoZoneExt_extract_obj hH1su hm6Ext
        unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRsu
        simp only [oS, array64_cons, array64_nil, sep_emp, List.length_cons,
          List.length_nil] at hRsu
        have hSuAt : lkLevelDataAt su (LkLevel.succ .zero).data m6 := by
          dsimp only [lkLevelDataAt]; rw [ite_eq_right (by rw [hsuNs]; decide)]
          have h16 : su + BitVec.ofNat 64 (8 + (0 + 1) * 8) = su + 16#64 := rfl
          rw [h16] at hRsu
          change (LeanObjHdr.bytesRep.atPtr su (lkMkCtorHdr 1 1 8) ⋆
            (cell64 (su + 8#64) 1#64 ⋆
              cell64 (su + 16#64) (LkLevel.succ .zero).data ⋆ _) ⋆ Rsu) m6 at hRsu
          exact ⟨lkMkCtorHdr 1 1 8, _, by
            rw [show su + 8#64 + ((lkMkCtorHdr 1 1 8).other.setWidth 64 <<< 3) = su + 16#64 by
              unfold lkMkCtorHdr; rw [BitVec.add_assoc]; rfl]; fperm hRsu⟩
        refine cCall_fullRec_ext hExSort ?_
        apply sfAssemblyCore_lift_ext hC.hMkSortExt
        dsimp only [lkExprMkSortExtSpec]
        obtain ⟨regsT, liveT, rmT, RT, hmT, _, hKeepT, hInsT⟩ := lkTwoZoneExt_unpack_mh hm6Ext
        refine ⟨(LkLevel.succ .zero).data, regsT, liveT, rmT, RT, hSuAt, hmT,
          fun m6o _ hm6o => ?_, fun tOk m7 htOk => ?_⟩
        · have hm6oExt := hKeepT regsT m6o ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm6o
          refine sfCb_drop_leaf1_oom (F := TcTail1) hFrTc1
            hH1su (by simp [oS, lkMkCtorHdr, lkRcIsLastRef])
            (by simp [oS, LkObjPayload.children]) hm6oExt fun m6d hm6d => ?_
          have hErH1 : H1.erase su = H := by
            funext q; by_cases hqs : q = su
            · subst q; simp [LkHeapMap.erase, hHsuN]
            · simp [H1, LkHeapMap.erase, LkHeapMap.insert, hqs]
          rw [hErH1] at hm6d
          rw [ite_eq_left rfl]
          refine sfCb_tc_set_err_oom
            (by dsimp only [TcTail1] at hm6d; unfold lkTypeCheckerMem at hm6d; fperm hm6d)
            fun m6e hm6e => cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg
              (cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg
                (hExitOom (by unfold lkTypeCheckerMem; fperm hm6e)))))
        · rcases htOk with ⟨regsT', capT, hgeomT, ht0, htAl, htNs, h24T, hcapTEq, hliveTN, hm7⟩
          have hCapTLt : capT ≤ 2 ^ 64 := by rw [hcapTEq]; decide
          obtain ⟨hH1tN, hCsT, hm7Ext⟩ := sfCb_twoZoneExt_alloc_ctor1_u64 (tag := 3) (by decide)
            h24T hCapTLt hInsT hgeomT ht0 htAl htNs hliveTN hm7
          rw [hSortD] at hCsT hm7Ext
          rw [ite_eq_right ht0]
          have htNeSu : tOk ≠ su := fun h => by subst h; simp [LkHeapMap.insert] at hH1tN
          have hHtN : H tOk = none := by simpa [H1, LkHeapMap.insert, htNeSu] using hH1tN
          have hsuNe1 : su ≠ 1#64 := fun h => by rw [h] at hsuNs; exact absurd hsuNs (by decide)
          refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg
            (cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg ?_)))
          exact hAfterMk su tOk capS capT m7 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN
            hCsS hCsT (by dsimp only [TcTail1, TailBase, cacheP] at hm7Ext; fperm hm7Ext)
    cases io
    · rw [ite_eq_left rfl]
      have hlp1 : lpV = 1#64 := hLpIf rfl; subst hlp1
      refine cCall_fullRec_ext hExChk ?_
      apply sfAssemblyCore_lift_ext hC.hLower.hChkLvl
      dsimp only [lkTcCheckLevelSpec]
      refine ⟨1#64, _,
        by dsimp only [TcTail1] at hm4Tc; unfold lkTypeCheckerMem at hm4Tc; fperm hm4Tc, ?_⟩
      rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      refine ⟨st, rt, 0#64, _, by
        dsimp only [TcTail1, TailBase] at hm4Tc; unfold lkTypeCheckerMem at hm4Tc; fperm hm4Tc, ?_⟩
      dsimp only [lkCps, lkLevelCheckStructuralLiveSpec]
      refine ⟨hrt0, H, .zero, [], ext, TcTail1, htcH.1, hcs0, rfl, rfl, hFrTc1, hm4Tc,
        fun undef m5 _ hne hm5Tc => ?_⟩
      by_cases hu0 : undef = 0#64
      · rw [ite_eq_left hu0, ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        exact hMkSort m5 hm5Tc
      · rw [ite_eq_right hu0]
        have hErrZero : ∀ {kElse : Mem 64 → Prop} (code : BitVec 32), code ≠ 0#32 →
            lkTcSetErrSpec (tc, code, 0#64, 0#64, 0#64, ()) m5
              (fun () m5b =>
                if (0#32 : BitVec 32) = 0#32 then
                  mTcErrCode E0 tc 13#32 (fun ec => cCall1 E0 "lk_dec" t2 i32 (rt, 1#64, ())
                    (fun _ => scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5b
                else kElse m5b) (fun _ _ _ _ => False) := fun {_} code hcd => by
          dsimp only [lkTcSetErrSpec]
          refine ⟨0#32, 0#32, 0#64, 0#64, 0#64, _,
            by dsimp only [TcTail1] at hm5Tc; unfold lkTypeCheckerMem at hm5Tc; fperm hm5Tc, ?_⟩
          rw [ite_eq_right (fun h => h rfl)]
          intro m5b hm5b; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          dsimp only [mTcErrCode, mRd32]
          refine ⟨code, _, by unfold lkKernelDiagMem at hm5b; fperm hm5b, ?_⟩
          rw [ite_eq_left hcd]
          exact cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg
            (hExitDiag hcd (Or.inl ⟨Or.inl rfl, rfl⟩) (by unfold lkTypeCheckerMem; fperm hm5b)))
        by_cases hu2 : undef = 2#64
        · rw [ite_eq_left hu2]; exact hErrZero 15#32 (by decide)
        rw [ite_eq_right hu2]
        by_cases hu4 : undef = 4#64
        · rw [ite_eq_left hu4]; exact hErrZero 4#32 (by decide)
        rw [ite_eq_right hu4]
        by_cases hu6 : undef = 6#64
        · rw [ite_eq_left hu6]; exact hErrZero 13#32 (by decide)
        rw [ite_eq_right hu6]
        dsimp only [lkTcSetErrSpec]
        refine ⟨0#32, 0#32, 0#64, 0#64, 0#64, _,
          by dsimp only [TcTail1] at hm5Tc; unfold lkTypeCheckerMem at hm5Tc; fperm hm5Tc, ?_⟩
        rw [ite_eq_right (fun h => h rfl)]
        intro m5b hm5b
        have h96 : tc + 72#64 + 24#64 = tc + 96#64 := by rw [BitVec.add_assoc]; rfl
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hu0, not_false_eq_true]
        have hScalarErr : isTaggedScalar undef = true →
            lkIncSpec (undef, ()) m5b
              (fun () m2 => ∃ oldN R2, (cell64 (tc + 96#64) oldN ⋆ R2) m2 ∧
                ∀ m3, (cell64 (tc + 96#64) undef ⋆ R2) m3 →
                  mTcErrCode E0 tc 13#32 (fun ec => cCall1 E0 "lk_dec" t2 i32 (rt, 1#64, ())
                    (fun _ => scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m3)
              (fun _ _ _ _ => False) := fun hsc => by
          dsimp only [lkIncSpec]; rw [ite_eq_left (Or.inr hsc)]
          unfold lkKernelDiagMem at hm5b; rw [h96] at hm5b
          refine ⟨0#64, _, (by fperm hm5b : (cell64 (tc + 96#64) 0#64 ⋆ _) m5b), fun m5c hm5c => ?_⟩
          dsimp only [mTcErrCode, mRd32]
          refine ⟨13#32, _, by fperm hm5c, ?_⟩
          rw [ite_eq_left (by decide)]
          exact cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg
            (hExitDiag (by decide) (Or.inl ⟨Or.inr hsc, rfl⟩)
              (by unfold lkTypeCheckerMem lkKernelDiagMem; rw [h96]; fperm hm5c)))
        rcases hne hu0 with h2 | h4 | h6 | hsc | hlive
        · exact absurd h2 hu2
        · exact absurd h4 hu4
        · exact absurd h6 hu6
        · exact hScalarErr hsc
        · rcases hlive with h0 | hsc | ⟨oU, hoU⟩
          · exact absurd h0 hu0
          · exact hScalarErr hsc
          · refine lkTwoZoneExt_inc_step (by fperm hm5b) (Or.inr (Or.inr ⟨oU, hoU⟩))
              fun m5c hm5c => ?_
            unfold lkKernelDiagMem at hm5c; rw [h96] at hm5c
            refine ⟨0#64, _, (by fperm hm5c : (cell64 (tc + 96#64) 0#64 ⋆ _) m5c),
              fun m5d hm5d => ?_⟩
            dsimp only [mTcErrCode, mRd32]
            refine ⟨13#32, _, by fperm hm5d, ?_⟩
            rw [ite_eq_left (by decide)]
            obtain ⟨hpos, hlt⟩ := hRcBnd undef oU hoU
            exact cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg
              (hExitDiag (by decide) (Or.inr ⟨oU, hoU, rfl, hpos, hlt⟩)
                (by unfold lkTypeCheckerMem lkKernelDiagMem; rw [h96]; fperm hm5d)))
    · rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
      exact hMkSort m4 hm4Tc
  · rw [ite_eq_left rfl]
    refine sfCb_tc_set_err_oom
      (by dsimp only [TcTail1] at hm4Tc; unfold lkTypeCheckerMem at hm4Tc; fperm hm4Tc)
      fun m4e hm4e => hExitOom (by unfold lkTypeCheckerMem; fperm hm4e)
  · exact absurd (hEs0 ent hent) hstE

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 CodeSpecConj
#assert_std3 sfCbExtFrame
#assert_std3 sfCbStaticExtFrame
#assert_std3 sfCbKeepMeta
#assert_std3 sfCbKeepMeta_onFrame
#assert_std3 sfCb_lkEnvBlock_to_verCov
#assert_std3 sfCb_twoZoneExt_to_sfEnvLiveCoreAt
#assert_std3 sfCb_cvalHeapOf_of_core
#assert_std3 sfCb_denExpr_mono_of_cvalHeap
#assert_std3 obstruct_lkTcInit_lparams_zero_not_sfAssemblyInvH
#assert_std3 obstruct_checkLevel_lp0_not_tcLowerCicInvH
#assert_std3 obstruct_sfAssemblyCallbackBridgeH_vs_real_ad_check
#assert_std3 SfDiagCleanupStep
#assert_std3 SfDiagDropSafe
#assert_std3 sfDiagDropSafe_zero
#assert_std3 sfDiagDropSafe_of_zero_or_scalar
#assert_std3 sfCb_lkExtFramed_union
#assert_std3 sfCb_free_tc_twoZoneExt_safeDiag
#assert_std3 SfAssemblyInvLp0Diag
#assert_std3 SfLp0ReadOnlyTransfer
#assert_std3 sfCb_teardown_invLp0_u64
#assert_std3 sfCb_teardown_invLp0_u32
#assert_std3 sfCb_teardown_invLp0_ind_u32
#assert_std3 sfCb_exec_ad_ensure_sort_sort
#assert_std3 sfCb_exec_isDefEq_refl_pset4
#assert_std3 sfCb_exec_ad_is_def_eq_refl
#assert_std3 sfCb_exec_ind_is_def_eq_refl
#assert_std3 sfCb_sort0_htcH2
#assert_std3 sfCb_infer_sort0_step1

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
