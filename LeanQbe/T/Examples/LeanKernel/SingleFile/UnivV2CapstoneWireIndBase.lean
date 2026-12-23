/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — `SimpleInductV2` L1/L2 `v2HeapInv` Extern Adapters & Finisher Refutation
(`SingleFile/UnivV2CapstoneWireIndBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Exact-RC `v2HeapInv` Lifecycle Adapters:**
   discharges `v2LctxDestroySpec`, `v2NgenDestroySpec`, and `v2TcDestroySpec` (real compiled
   `lk_tc_destroy.body` via `lkTcClearErrExtCoreSpec` + `lkLctxDestroyExtSpec`) directly from
   already-proven L1/L2 C0 WPs!
2. **Exact-RC `v2HeapInv` Level, Expr, & List Adapters:**
   discharges `v2ListConsSpec` (generic over ANY `H ⊆_heap H'`-monotone `ElemReal`, discharging
   all `3` `lk_list_cons` obligations!), `v2ExprMkSortSpec`, `v2ExprMkConstSpec`,
   `v2LevelUnaryPredSpec` (`lk_level_is_never_zero` & `lk_level_normalizes_to_zero`),
   `v2LevelIsGeqSpec`, `v2ExprInst1Spec`, and `v2ExprEqvSpec` from `sfMpzBoundLeCompiledEnv`!
3. **Honest Kernel-Verified Refutation (`v2CtorValSetUnsafeSpec_shared_store_false`):**
   proves that MR 159's `v2CtorValSetUnsafeSpec` (which omits uniqueness `o ∉ HeapReach H (rcSupp
   R)` while requiring `LkHeapLeOn (HeapReach H (rcSupp R)) H H'`) is mathematically refutable
   (`→ False`) for real compiled `lk_ctor_val_set_unsafe.body` on any shared `LkConstructorVal`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeTcBase
open UnivTcCicRuntimeWpBase (LkExprEmptyMData lkHeapObjsMem_to_levelMemAt)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_unpack_mh)
open UnivTcCicEnvWpCtors (lkListConsExtSpec lkExprMkSortExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcWhnfDeepWpBase (LkHeapNoDanglingH LkLiveObjAtH rcAdd1 rcSupp)
open UnivAlgExprWpBase (lkAlgRc_split_multiHeap rcAddList)
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro LkProtected)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach lkHeapReachPart
  lkHeapMpzBoundWfOnReach_of_leOn lkHeapStrictSub_le)
open UnivMpzBoundLeCoreOps (lkAlgLe_split_multiHeap_sub)
open UnivMpzBoundLeNats (LkNameNatsBound LkLevelNatsBound LkExprNatsBound
  liveLevelIn_to_natsBound liveExprIn_to_natsBound
  liveNameIn_to_natsBound liveLevelsIn_to_natsBound
  liveLevelIn_natsBound_mpzOnReach liveExprIn_natsBound_mpzOnReach
  lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeLInstLvl1 (lkAlgLe_expr_mk_sort lkAlgLe_expr_mk_const)
open UnivMpzBoundLeLvlBase (LkTempStateLe lkTempStateLe_init lkTempStateLe_to_algHeapInvLe)
open UnivMpzBoundLeLvlGeq (lkLevelIsGeqLeSpec)
open UnivMpzBoundLeInstCore (lkExprInstantiate1LeSpec)
open UnivMpzBoundLePart3b (lkExprNatsBound_instantiatePure_live)
open UnivAlgExprWpInstCore (lkExprMaxSubMDataDepth)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivV2AccelTcSafeTopBridgeBase (lkTcClearErrExtCoreSpec lkTcClearErrExtCoreSpec_mono)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireIndBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem ib_bagAdd_v2Opt_eq (x : BitVec 64) (R : Bag) :
    bagAdd (v2BagOfOptPtr x) R = if x = 0#64 then R else rcAdd1 R x := by
  funext q; unfold v2BagOfOptPtr bagAdd bagEmpty bagSingle rcAdd1
  by_cases hx : x = 0#64
  · rw [ite_eq_left hx, ite_eq_left hx]; omega
  · rw [ite_eq_right hx, ite_eq_right hx]
    by_cases hq : q = x <;> simp [hq] <;> omega

private theorem ib_decOpt_step {rt x : BitVec 64} {H : LkHeapMap} {R : Bag}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F) (h : v2HeapInv H (bagAdd (v2BagOfOptPtr x) R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H' R → (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m Q X := by
  rw [ib_bagAdd_v2Opt_eq] at h
  by_cases hx : x = 0#64
  · rw [ite_eq_left hx] at h; subst hx
    refine Or.inl (Or.inr ?_)
    dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inl rfl)]
    exact hQ 0#32 H m (LkHeapLeOn.refl _ H) (fun _ o ho => ⟨o, ho, rfl⟩) h hm
  · rw [ite_eq_right hx] at h
    exact v2HeapInv_dec hFr h hm hQ

private theorem ib_decOpt_extOrDecode {rt x : BitVec 64} {H : LkHeapMap} {R : Bag}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F) (h : v2HeapInv H (bagAdd (v2BagOfOptPtr x) R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H' R → (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtOrDecodeSpec (rt, x, ()) m Q X :=
  Or.inl (ib_decOpt_step hFr h hm hQ)

private theorem ib_lkHeapLeOn_reach_trans_sub {H0 H1 H2 : LkHeapMap} {R : BitVec 64 → Nat}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
  lkHeapLeOn_reach_trans h01 h12

private theorem ib_subPay_trans {H0 H1 H2 : LkHeapMap}
    (h01 : ∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
    (h12 : ∀ p o', H2 p = some o' → ∃ o1, H1 p = some o1 ∧ o'.pay = o1.pay) :
    ∀ p o', H2 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay := fun p o2 h2 =>
  let ⟨o1, h1, e12⟩ := h12 p o2 h2
  let ⟨o0, h0, e01⟩ := h01 p o1 h1
  ⟨o0, h0, e12.trans e01⟩

private theorem ib_tcTmp_split (lh de1 de2 dnm : BitVec 64) (R : Bag) :
    bagAdd (v2BagOfTcTmp lh de1 de2 dnm) R =
      bagAdd (v2BagOfOptPtr de1) (bagAdd (v2BagOfOptPtr de2)
        (bagAdd (v2BagOfOptPtr dnm) (bagAdd (v2BagOfOptPtr lh) R))) := by
  funext q; simp only [v2BagOfTcTmp, bagAdd]; omega

private theorem ib_reach_mono_bagAdd_r {H : LkHeapMap} {A B : Bag} {q : BitVec 64}
    (h : HeapReach H (rcSupp B) q) : HeapReach H (rcSupp (bagAdd A B)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, bagAdd] at hp ⊢; omega) h

private theorem ib_reach_mono_rcAdd1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : HeapReach H (rcSupp R) q) : HeapReach H (rcSupp (rcAdd1 R x)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, rcAdd1] at hp ⊢; split <;> omega) h

private theorem ib_region_mem_iff {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hm : region p n m) (k : BitVec 64) :
    k ∈ m ↔ ∃ i : Nat, i < n ∧ k = p + BitVec.ofNat 64 i := by
  obtain ⟨bs, hl, rfl⟩ := hm; rw [mem_At_iff, hl]

private theorem ib_extFramed_replace_cell64 {ext : AllocMap} {a v1 v2 : BitVec 64}
    {R : Mem 64 → Prop} (h : LkExtFramed ext (cell64 a v1 ⋆ R)) :
    LkExtFramed ext (cell64 a v2 ⋆ R) := by
  intro q c hqc m hm
  obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp hm
  let mA0 := (Int.toBytes 8 v1.toInt).At a
  have hDom : ∀ k, k ∈ mA0 ↔ k ∈ mA := fun k => by
    have hA0 : cell64 a v1 mA0 := rfl
    rw [cell64_eq_cell] at hA0 hA
    have h1 := ib_region_mem_iff (cell_to_region (b := 8) hA0) k
    have h2 := ib_region_mem_iff (cell_to_region (b := 8) hA) k
    rw [h1, h2]
  have hd0 : mA0.inter mR = ∅ := by
    ext k; have hk := congrArg (·[k]?) hd
    simp only [inter_eq, getElem?_inter, getElem?_empty] at hk ⊢
    by_cases hr : k ∈ mR
    · rw [ite_eq_left hr] at hk ⊢
      cases ha : mA0[k]? with
      | none => rfl
      | some _ =>
        have hma := (hDom k).mp (mem_iff_isSome_getElem?.mpr (by simp [ha]))
        obtain ⟨_, v⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hma)
        rw [v] at hk; cases hk
    · rw [ite_eq_right hr]
  have hq0 := h q c hqc (mA0.union mR) (sep_iff.mpr ⟨mA0, mR, rfl, hd0, rfl, hR⟩)
  rw [← hu, union_eq, mem_union_iff]; rw [union_eq, mem_union_iff] at hq0
  exact hq0.imp (hDom q).mp id

private theorem ib_extFramed_replace_cell32 {ext : AllocMap} {a : BitVec 64} {v1 v2 : BitVec 32}
    {R : Mem 64 → Prop} (h : LkExtFramed ext (cell (t := i32) a v1 ⋆ R)) :
    LkExtFramed ext (cell (t := i32) a v2 ⋆ R) := by
  intro q c hqc m hm
  obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp hm
  obtain ⟨mA0, hA0⟩ : ∃ mA0, cell (t := i32) a v1 mA0 := ⟨_, rfl⟩
  have hDom : ∀ k, k ∈ mA0 ↔ k ∈ mA := fun k => by
    have h1 := ib_region_mem_iff (cell_to_region (b := 4) hA0) k
    have h2 := ib_region_mem_iff (cell_to_region (b := 4) hA) k
    rw [h1, h2]
  have hd0 : mA0.inter mR = ∅ := by
    ext k; have hk := congrArg (·[k]?) hd
    simp only [inter_eq, getElem?_inter, getElem?_empty] at hk ⊢
    by_cases hr : k ∈ mR
    · rw [ite_eq_left hr] at hk ⊢
      cases ha : mA0[k]? with
      | none => rfl
      | some _ =>
        have hma := (hDom k).mp (mem_iff_isSome_getElem?.mpr (by simp [ha]))
        obtain ⟨_, v⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hma)
        rw [v] at hk; cases hk
    · rw [ite_eq_right hr]
  have hq0 := h q c hqc (mA0.union mR) (sep_iff.mpr ⟨mA0, mR, rfl, hd0, hA0, hR⟩)
  rw [← hu, union_eq, mem_union_iff]; rw [union_eq, mem_union_iff] at hq0
  exact hq0.imp (hDom q).mp id

private theorem ib_extFramed_congr {ext : AllocMap} {P Q : Mem 64 → Prop}
    (hEq : ∀ m, P m → Q m) (h : LkExtFramed ext Q) : LkExtFramed ext P :=
  fun q c hqc m hm => h q c hqc m (hEq m hm)

private theorem ib_extFramed_sfLctx_sameDom {ext : AllocMap} {lctx lh ln lp : BitVec 64}
    {F : Mem 64 → Prop} (h : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ F)) :
    LkExtFramed ext (sfLocalCtxMem lctx 1#64 0#64 lp ⋆ F) := by
  have h1 : LkExtFramed ext (cell64 lctx lh ⋆ (cell64 (lctx + 8#64) ln ⋆
      cell64 (lctx + 16#64) lp ⋆ F)) :=
    ib_extFramed_congr (fun _ hm => by unfold sfLocalCtxMem; fperm hm) h
  have h2 := ib_extFramed_replace_cell64 (v2 := 1#64) h1
  have h3 : LkExtFramed ext (cell64 (lctx + 8#64) ln ⋆ (cell64 lctx 1#64 ⋆
      cell64 (lctx + 16#64) lp ⋆ F)) := ib_extFramed_congr (fun _ hm => by fperm hm) h2
  have h4 := ib_extFramed_replace_cell64 (v2 := 0#64) h3
  exact ib_extFramed_congr (fun _ hm => by unfold sfLocalCtxMem at hm; fperm hm) h4

private theorem ib_extFramed_sfNgen_sameDom {ext : AllocMap} {ng pfx idx : BitVec 64}
    {F : Mem 64 → Prop} (h : LkExtFramed ext (sfNameGenMem ng pfx idx ⋆ F)) :
    LkExtFramed ext (sfNameGenMem ng 1#64 0#64 ⋆ F) := by
  have h1 : LkExtFramed ext (cell64 ng pfx ⋆ (cell64 (ng + 8#64) idx ⋆ F)) :=
    ib_extFramed_congr (fun _ hm => by unfold sfNameGenMem; fperm hm) h
  have h2 := ib_extFramed_replace_cell64 (v2 := 1#64) h1
  have h3 : LkExtFramed ext (cell64 (ng + 8#64) idx ⋆ (cell64 ng 1#64 ⋆ F)) :=
    ib_extFramed_congr (fun _ hm => by fperm hm) h2
  have h4 := ib_extFramed_replace_cell64 (v2 := 0#64) h3
  exact ib_extFramed_congr (fun _ hm => by unfold sfNameGenMem at hm; fperm hm) h4

public section

/-! ## 1. Lifecycle `v2HeapInv` Adapters (`lk_lctx_destroy`, `lk_ngen_destroy`, `lk_tc_destroy`) -/

/-- Direct `UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec → v2LctxDestroySpec` adapter
(`0` extra hypotheses!). -/
theorem v2_lctxDestroy_of_ext {xs m Q X} (h : v2LctxDestroySpec xs m Q X) :
    UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec xs m Q X := by
  rcases xs with ⟨rt, lctx, ⟨⟩⟩
  rcases h with ⟨lh, ln, lp, H, ext, R, F, hInv, hFr, hm, hQ⟩
  refine ⟨lh, ln, lp, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F,
    by fperm hm, fun m1 hm1 => ?_⟩
  have hFr1 : LkExtFramed ext (sfLocalCtxMem lctx 1#64 0#64 lp ⋆ F) :=
    ib_extFramed_sfLctx_sameDom hFr
  refine ib_decOpt_extOrDecode hFr1 hInv (by fperm hm1) fun _ H' m2 hle hsub hInv' hm2 =>
    hQ H' m2 hle hsub hInv' (by fperm hm2)

/-- Direct `lkNgenDestroyExtSpec → v2NgenDestroySpec` adapter (`0` extra hypotheses!). -/
theorem v2_ngenDestroy_of_ext {xs m Q X} (h : v2NgenDestroySpec xs m Q X) :
    lkNgenDestroyExtSpec xs m Q X := by
  rcases xs with ⟨rt, ng, ⟨⟩⟩
  rcases h with ⟨pfx, idx, H, ext, R, F, hInv, hFr, hm, hQ⟩
  refine ⟨pfx, idx, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F,
    by unfold sfNameGenMem at hm; unfold lkNameGenMem; fperm hm, fun m1 hm1 => ?_⟩
  have hFr1 : LkExtFramed ext (sfNameGenMem ng 1#64 0#64 ⋆ F) :=
    ib_extFramed_sfNgen_sameDom hFr
  have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (sfNameGenMem ng 1#64 0#64 ⋆ F)) m1 := by
    unfold lkNameGenMem at hm1; unfold sfNameGenMem; fperm hm1
  refine ib_decOpt_extOrDecode hFr1 hInv hm1' fun _ H' m2 hle hsub hInv' hm2 =>
    hQ H' m2 hle hsub hInv' (by fperm hm2)

/-- Exact-RC `lk_tc_destroy` spec backed by `lkTcClearErrExtCoreSpec` +
`UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec` (handling arbitrary heap `lctx.head` and
arbitrary `ext : AllocMap`!). -/
@[expose] def lkTcDestroyFullExtSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    lkCps lkTcClearErrExtCoreSpec (tc, ()) (fun () m1 =>
      ∃ (st rt : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 tc st ⋆ cell64 st rt ⋆ R1) m1 ∧
        lkCps UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec (rt, tc + 8#64, ()) (fun () m2 =>
          ∃ (olps ohooks : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (tc + 40#64) olps ⋆ cell64 (tc + 104#64) ohooks ⋆ R2) m2 ∧
            ∀ m3, (cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆ R2) m3 →
              Q () m3) m1) m

/-- Compiled QBE WP of `lk_tc_destroy.body` for `lkTcDestroyFullExtSpec`. -/
theorem lk_tc_destroy_fullExt_wp (Γ : Env)
    (hClr : Γ.Has "lk_tc_clear_err" lkTcClearErrExtCoreSpec)
    (hLctxD : Γ.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec) :
    ∀ xs m Q X, lkTcDestroyFullExtSpec xs m Q X → Func.wp Γ lk_tc_destroy.body xs m Q X := by
  dsimp [lk_tc_destroy]; rintro ⟨tc, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_destroy_body; dsimp only [lkTcDestroyFullExtSpec] at h
  have hLctxM : SpecMono UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec := by
    rintro ⟨rt, lc, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨hd, ni, pl, R, hm0, hk⟩ hi
    exact ⟨hd, ni, pl, R, hm0, fun m1 hm1 =>
      lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => hi _ _ hq⟩
  refine wp_call_m hClr lkTcClearErrExtCoreSpec_mono h fun () m1 ⟨st, rt, R1, hm1, hd⟩ => ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hLctxD hLctxM hd fun () m2 ⟨ol, oh, R2, hm2, hk⟩ => ?_
    sym => fsteps; ftactic => rename_i m3 hm3; framecalc using hm3

private theorem ib_extFramed_sfTc_diagClear {ext : AllocMap}
    {tc st lh ln lp lps rd mrd fl de1 de2 dnm hooks nms : BitVec 64}
    {ds er err pad : BitVec 32} {F : Mem 64 → Prop}
    (h : LkExtFramed ext
      (sfTcMem tc st lh ln lp ds er lps rd mrd fl err pad de1 de2 dnm hooks nms ⋆ F)) :
    LkExtFramed ext
      (sfTcMem tc st lh ln lp ds er lps rd mrd fl 0#32 pad 0#64 0#64 0#64 hooks nms ⋆ F) := by
  have h1 : LkExtFramed ext (cell (t := i32) (tc + 72#64) err ⋆
      (cell64 tc st ⋆ FullWpL1Env2.sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
       cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
       cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆
       cell64 (tc + 56#64) mrd ⋆ cell64 (tc + 64#64) fl ⋆
       cell (t := i32) (tc + 72#64 + 4#64) pad ⋆
       cell64 (tc + 72#64 + 8#64) de1 ⋆ cell64 (tc + 72#64 + 16#64) de2 ⋆
       cell64 (tc + 72#64 + 24#64) dnm ⋆
       cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆ F)) :=
    ib_extFramed_congr (fun _ hm => by unfold sfTcMem sfKernelDiagMem; fperm hm) h
  have h1' := ib_extFramed_replace_cell32 (v2 := 0#32) h1
  have h2 : LkExtFramed ext (cell64 (tc + 72#64 + 8#64) de1 ⋆
      (cell64 tc st ⋆ FullWpL1Env2.sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
       cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
       cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆
       cell64 (tc + 56#64) mrd ⋆ cell64 (tc + 64#64) fl ⋆
       cell (t := i32) (tc + 72#64) 0#32 ⋆ cell (t := i32) (tc + 72#64 + 4#64) pad ⋆
       cell64 (tc + 72#64 + 16#64) de2 ⋆ cell64 (tc + 72#64 + 24#64) dnm ⋆
       cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆ F)) :=
    ib_extFramed_congr (fun _ hm => by fperm hm) h1'
  have h2' := ib_extFramed_replace_cell64 (v2 := 0#64) h2
  have h3 : LkExtFramed ext (cell64 (tc + 72#64 + 16#64) de2 ⋆
      (cell64 tc st ⋆ FullWpL1Env2.sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
       cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
       cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆
       cell64 (tc + 56#64) mrd ⋆ cell64 (tc + 64#64) fl ⋆
       cell (t := i32) (tc + 72#64) 0#32 ⋆ cell (t := i32) (tc + 72#64 + 4#64) pad ⋆
       cell64 (tc + 72#64 + 8#64) 0#64 ⋆ cell64 (tc + 72#64 + 24#64) dnm ⋆
       cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆ F)) :=
    ib_extFramed_congr (fun _ hm => by fperm hm) h2'
  have h3' := ib_extFramed_replace_cell64 (v2 := 0#64) h3
  have h4 : LkExtFramed ext (cell64 (tc + 72#64 + 24#64) dnm ⋆
      (cell64 tc st ⋆ FullWpL1Env2.sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
       cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
       cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆
       cell64 (tc + 56#64) mrd ⋆ cell64 (tc + 64#64) fl ⋆
       cell (t := i32) (tc + 72#64) 0#32 ⋆ cell (t := i32) (tc + 72#64 + 4#64) pad ⋆
       cell64 (tc + 72#64 + 8#64) 0#64 ⋆ cell64 (tc + 72#64 + 16#64) 0#64 ⋆
       cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆ F)) :=
    ib_extFramed_congr (fun _ hm => by fperm hm) h3'
  have h4' := ib_extFramed_replace_cell64 (v2 := 0#64) h4
  exact ib_extFramed_congr (fun _ hm => by unfold sfTcMem sfKernelDiagMem at hm; fperm hm) h4'

/-- Direct `lkTcDestroyFullExtSpec → v2TcDestroySpec` adapter (`0` extra hypotheses!). -/
theorem v2_tcDestroy_of_fullExt {xs m Q X} (h : v2TcDestroySpec xs m Q X) :
    lkTcDestroyFullExtSpec xs m Q X := by
  rcases xs with ⟨tcRaw, ⟨⟩⟩
  rcases h with ⟨rt, stRaw, lh, ln, lp, ds, er, lps, rd, mrd, fuel, err, pad,
    de1, de2, dnm, hooks, nms, H, ext, R, F, hInv, hFr, hm, hQ⟩
  dsimp only [lkTcDestroyFullExtSpec, lkCps, lkTcClearErrExtCoreSpec]
  have hDiag : (cell64 tcRaw stRaw ⋆ cell64 stRaw rt ⋆
      lkKernelDiagMem (tcRaw + 72#64) err pad de1 de2 dnm ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       FullWpL1Env2.sfLocalCtxMem (tcRaw + 8#64) lh ln lp ⋆
       cell (t := i32) (tcRaw + 32#64) ds ⋆ cell (t := i32) (tcRaw + 36#64) er ⋆
       cell64 (tcRaw + 40#64) lps ⋆ cell64 (tcRaw + 48#64) rd ⋆
       cell64 (tcRaw + 56#64) mrd ⋆ cell64 (tcRaw + 64#64) fuel ⋆
       cell64 (tcRaw + 104#64) hooks ⋆ cell64 (tcRaw + 112#64) nms ⋆ F)) m := by
    unfold sfTcMem sfKernelDiagMem at hm; unfold lkKernelDiagMem; fperm hm
  refine ⟨stRaw, rt, err, pad, de1, de2, dnm, _, hDiag, fun m1 hm1 => ?_⟩
  have hFr1 : LkExtFramed ext
      (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
       cell64 stRaw rt ⋆ F) :=
    ib_extFramed_congr (fun _ hm0 => by fperm hm0)
      (ib_extFramed_sfTc_diagClear
        (F := cell64 stRaw rt ⋆ F)
        (ib_extFramed_congr (fun _ hm0 => by fperm hm0) hFr))
  have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
       cell64 stRaw rt ⋆ F)) m1 := by
    unfold lkKernelDiagMem at hm1; unfold sfTcMem sfKernelDiagMem; fperm hm1
  have hStepOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : Bag) (m0 : Mem 64)
      (K0 : Mem 64 → Prop),
      v2HeapInv H0 (bagAdd (v2BagOfOptPtr x) Rx) →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
        (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
         cell64 stRaw rt ⋆ F)) m0 →
      (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 →
        (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H1 Rx →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
           cell64 stRaw rt ⋆ F)) m1 → K0 m1) →
      (if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
    intro x H0 Rx m0 K0 h0 hm0 hk0
    by_cases hx : x ≠ 0#64
    · rw [ite_eq_left hx]
      exact ib_decOpt_step hFr1 h0 hm0 fun _ H1 m1 hle hsub h1 hm1 => hk0 H1 m1 hle hsub h1 hm1
    · rw [ite_eq_right hx]
      have hx0 : x = 0#64 := Classical.not_not.mp hx; subst hx0
      rw [ib_bagAdd_v2Opt_eq, ite_eq_left rfl] at h0
      exact hk0 H0 m0 (LkHeapLeOn.refl _ H0) (fun _ o ho => ⟨o, ho, rfl⟩) h0 hm0
  rw [ib_tcTmp_split] at hInv
  refine hStepOpt de1 H _ m1 _ hInv hm1' fun H1 m2 hle1 hsub1 h1 hm2 => ?_
  refine hStepOpt de2 H1 _ m2 _ h1 hm2 fun H2 m3 hle2 hsub2 h2 hm3 => ?_
  refine hStepOpt dnm H2 _ m3 _ h2 hm3 fun H3 m4 hle3 hsub3 h3 hm4 => ?_
  have hle1' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H1 :=
    hle1.anti fun _ hr => ib_reach_mono_bagAdd_r (ib_reach_mono_bagAdd_r hr)
  have hle2' : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H1 H2 :=
    hle2.anti fun _ hr => ib_reach_mono_bagAdd_r hr
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H3 :=
    ib_lkHeapLeOn_reach_trans_sub (ib_lkHeapLeOn_reach_trans_sub hle1' hle2') hle3
  have hsub03 := ib_subPay_trans (ib_subPay_trans hsub1 hsub2) hsub3
  refine ⟨stRaw, rt, _, by unfold sfTcMem at hm4; fperm hm4, ?_⟩
  have hFrL : LkExtFramed ext (sfLocalCtxMem (tcRaw + 8#64) lh ln lp ⋆
      (cell64 tcRaw stRaw ⋆ cell (t := i32) (tcRaw + 32#64) ds ⋆
       cell (t := i32) (tcRaw + 36#64) er ⋆ cell64 (tcRaw + 40#64) lps ⋆
       cell64 (tcRaw + 48#64) rd ⋆ cell64 (tcRaw + 56#64) mrd ⋆
       cell64 (tcRaw + 64#64) fuel ⋆ sfKernelDiagMem (tcRaw + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
       cell64 (tcRaw + 104#64) hooks ⋆ cell64 (tcRaw + 112#64) nms ⋆ cell64 stRaw rt ⋆ F)) :=
    ib_extFramed_congr (fun _ hm0 => by
      unfold sfTcMem FullWpL1Env2.sfLocalCtxMem; unfold sfLocalCtxMem at hm0; fperm hm0) hFr1
  refine v2_lctxDestroy_of_ext ⟨lh, ln, lp, H3, ext, R, _, h3, hFrL,
    by unfold sfTcMem FullWpL1Env2.sfLocalCtxMem at hm4; unfold sfLocalCtxMem; fperm hm4,
    fun H4 m5 hle34 hsub34 h4 hm5 => ?_⟩
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
    ib_lkHeapLeOn_reach_trans_sub (hle03.anti fun _ hr => ib_reach_mono_bagAdd_r hr) hle34
  have hsub04 := ib_subPay_trans hsub03 hsub34
  refine ⟨lps, hooks, _, by fperm hm5, fun m6 hm6 => hQ H4 m6 hle04 hsub04 h4 ?_⟩
  unfold sfLocalCtxMem at hm6; unfold sfTcMem FullWpL1Env2.sfLocalCtxMem; fperm hm6

/-! ## 2. List, Level, & Expr `v2HeapInv` Adapters (`sfMpzBoundLeCompiledEnv`) -/

/-- Generic `lkListConsExtSpec → v2ListConsSpec ElemReal` adapter (discharging ALL `3`
`lk_list_cons` obligations in `v2L12RtOk` in `1` line each!). -/
theorem v2_listCons_of_ext {α : Type} {ElemReal : LkHeapMap → BitVec 64 → α → Prop}
    (hMono : ∀ {H H' : LkHeapMap} {p : BitVec 64} {a : α},
      H ⊆_heap H' → ElemReal H p a → ElemReal H' p a)
    {xs m Q X} (h : v2ListConsSpec ElemReal xs m Q X) :
    lkListConsExtSpec xs m Q X := by
  rcases xs with ⟨rt, hd, tl, ⟨⟩⟩
  rcases h with ⟨H, ext, R, a, as, F, hInv, hFr, ha, has, hm, hQ⟩
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1' => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1'
    have hSwap : rcAdd1 (rcAdd1 R hd) tl = rcAdd1 (rcAdd1 R tl) hd := by
      funext q; unfold rcAdd1; split <;> split <;> omega
    refine v2HeapInv_dec hFr (hSwap ▸ hInv) hm1TZ fun _ H1 m2 hle1 _ h1 hm2 => ?_
    refine v2HeapInv_dec hFr h1 hm2 fun _ H2 m3 hle2 _ h2 hm3 => ?_
    have hle1R : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti fun q hq => ib_reach_mono_rcAdd1 hq
    exact hQ 0#64 H2 m3 (lkHeapLeOn_reach_trans hle1R hle2)
      (by rw [ite_eq_left rfl]; exact h2) (fun h0 => absurd rfl h0) hm3
  · rcases hres with ⟨regs', cap, hgeom, hp0, hpAl, hpNs, hcap24, hcapEq, hpLiveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 1 2 0, cap := cap, pay := .ctor [hd, tl] [] }
    have hwfEo : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
      exact ⟨by decide, rfl, by simp [lkMaxCtorNumObjs], by omega, hcapLt⟩
    have hcsEo : LkObjCsSzWf eo := fun os sc hp => by
      dsimp only [eo] at hp; cases hp
      dsimp only [eo]
      exact ⟨by simp [lkMkCtorHdr]; decide,
        by show (lkMkCtorHdr 1 2 0).csSz.toNat ≤ cap; rw [hcapEq]; decide⟩
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo, LkObjPayload.atPtr]
      rw [array64_cons, array64_cons, array64_nil, bytes_nil, sep_emp, sep_emp,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
      fperm hm'
    obtain ⟨hHnone, hmTZ'⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (show (lkMkCtorHdr 1 2 0).rc ≠ 0#32 by decide) hpLiveNone hwfEo rfl hm1Pay
    have hRlist : rcAddList R [hd, tl] = rcAdd1 (rcAdd1 R hd) tl := by
      funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> omega
    have hhdL : LkLiveObjAtH H hd :=
      hInv.1.2.2.2.2.2.2.2 hd (by unfold rcSupp rcAdd1; simp; omega)
    have htlL : LkLiveObjAtH H tl :=
      hInv.1.2.2.2.2.2.2.2 tl (by unfold rcSupp rcAdd1; simp)
    have hMdP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
      intro e he
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at hoth
        · cases hpe
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at ht
        · cases hpe
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at hoth
        · cases hpe
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at hoth
        · cases hpe
    have ⟨hle, hInv'⟩ := v2HeapInv_insert_fresh_steal (hRlist ▸ hInv) hp0 hpNs hHnone rfl rfl
      (fun _ _ _ _ _ h => by cases h) hcsEo (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact hhdL
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact htlL
          · cases hc2) hMdP
    have hListMono : ∀ (xs0 : List α) (q : BitVec 64),
        LkListRealizes H LkPersistMap.empty (fun x y => ElemReal H y x) xs0 q →
        LkListRealizes (H.insert p eo) LkPersistMap.empty
          (fun x y => ElemReal (H.insert p eo) y x) xs0 q := by
      intro xs0; induction xs0 with
      | nil => intro q hq; exact hq
      | cons x xs' ih =>
        intro q ⟨xp, qp, hc, hx, hxs⟩
        exact ⟨xp, qp, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, hMono hle hx, ih qp hxs⟩
    have hConsLive : LkListRealizes (H.insert p eo) LkPersistMap.empty
        (fun x y => ElemReal (H.insert p eo) y x) (a :: as) p :=
      ⟨hd, tl, ⟨hp0, hpNs, Or.inl ⟨eo, lkHeapMap_insert_self H p eo,
        by dsimp only [eo, lkMkCtorHdr]; decide, rfl, rfl⟩⟩, hMono hle ha, hListMono as tl has⟩
    exact hQ p (H.insert p eo) m' hle.to_on
      (by rw [ite_eq_right hp0]; exact hInv') (fun _ => hConsLive) hmTZ'

/-- Direct `lkExprMkSortExtSpec → v2ExprMkSortSpec` adapter (`0` extra hypotheses!). -/
theorem v2_exprMkSort_of_ext {xs m Q X} (h : v2ExprMkSortSpec xs m Q X) :
    lkExprMkSortExtSpec xs m Q X := by
  rcases xs with ⟨rt, uP, ⟨⟩⟩
  rcases h with ⟨H, ext, R, u, F, hInv, hFr, hu, hdb, hm, hQ⟩
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (rcAdd1 R uP))) H
      (lkHeapReachPart H (rcSupp (rcAdd1 R uP))) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have huSub : LiveLevelIn (lkHeapReachPart H (rcSupp (rcAdd1 R uP))) uP u :=
    liveLevelIn_mono_on hLeSub (fun _ _ hx he => TwoZoneReach.step hx he)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hu
  have huNb : LkLevelNatsBound u := liveLevelIn_to_natsBound hSub.2.1 huSub
  have hB0 : LkHeapMpzBoundWfOnReach H (rcSupp R) :=
    ⟨hInv.2.1, fun p o a s d ls c hr hp hpay =>
      hInv.2.2 p o a s d ls c (ib_reach_mono_rcAdd1 hr) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hInv.1.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> omega)
  refine lkAlgLe_expr_mk_sort hFr hInv.1 hu hdb hm fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hLive0 hB0 (fun _ h => h)
    hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2 trivial huNb)
  exact hQ r H' m' hle ⟨hSt', hB'⟩ (fun hr0 => (hres hr0).2) hm'

/-- Direct `lkExprMkConstExtSpec → v2ExprMkConstSpec` adapter (`0` extra hypotheses!). -/
theorem v2_exprMkConst_of_ext {xs m Q X} (h : v2ExprMkConstSpec xs m Q X) :
    lkExprMkConstExtSpec xs m Q X := by
  rcases xs with ⟨rt, nmP, usP, ⟨⟩⟩
  rcases h with ⟨H, ext, R, nm, us, F, hInv, hFr, hnm, hus, hdb, hm, hQ⟩
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (rcAdd1 (rcAdd1 R nmP) usP))) H
      (lkHeapReachPart H (rcSupp (rcAdd1 (rcAdd1 R nmP) usP))) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hcl : HeapClosed H (HeapReach H (rcSupp (rcAdd1 (rcAdd1 R nmP) usP))) :=
    fun _ _ hx he => TwoZoneReach.step hx he
  have hnmNb : LkNameNatsBound nm := liveNameIn_to_natsBound hSub.2.1
    (liveNameIn_mono_on hLeSub hcl (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp; omega)) hnm)
  have husNb : ∀ u ∈ us, LkLevelNatsBound u := liveLevelsIn_to_natsBound hSub.2.1
    (liveLevelsIn_mono_on hLeSub hcl (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hus)
  have hB0 : LkHeapMpzBoundWfOnReach H (rcSupp R) :=
    ⟨hInv.2.1, fun p o a s d ls c hr hp hpay =>
      hInv.2.2 p o a s d ls c (ib_reach_mono_rcAdd1 (ib_reach_mono_rcAdd1 hr)) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hInv.1.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> split <;> omega)
  refine lkAlgLe_expr_mk_const hFr hInv.1 hnm hus hdb hm fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hLive0 hB0 (fun _ h => h)
    hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2 trivial ⟨hnmNb, husNb⟩)
  exact hQ r H' m' hle ⟨hSt', hB'⟩ (fun hr0 => (hres hr0).2) hm'

/-- Direct `lkLevelIsNeverZeroSpec → v2LevelUnaryPredSpec` adapter (`0` extra hypotheses!). -/
theorem v2_levelIsNeverZero_of_core {xs m Q X} (h : v2LevelUnaryPredSpec xs m Q X) :
    lkLevelIsNeverZeroSpec xs m Q X := by
  rcases xs with ⟨rt, u, ⟨⟩⟩
  rcases h with ⟨H, ext, R, lu, F, _, _, hu, _, hm, hQ⟩
  obtain ⟨regs, live, addrs, mR, _, hdom, hwfO, hLift, hObjs, hRep⟩ := lkTwoZoneExt_split_ro hm
  exact ⟨LiveNatIn H, lu, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu,
    fun res regs' m' hgeom hm' hres => hQ res m'
      (by
        rcases hres with rfl | rfl
        · cases lu.isNeverZero <;> simp
        · exact Or.inr (Or.inr rfl))
      (hRep regs' m' hgeom hm')⟩

/-- Direct `lkLevelNormalizesToZeroSpec → v2LevelUnaryPredSpec` adapter (`0` extra hypotheses!). -/
theorem v2_levelNormToZero_of_core {xs m Q X} (h : v2LevelUnaryPredSpec xs m Q X) :
    lkLevelNormalizesToZeroSpec xs m Q X := by
  rcases xs with ⟨rt, u, ⟨⟩⟩
  rcases h with ⟨H, ext, R, lu, F, _, _, hu, _, hm, hQ⟩
  obtain ⟨regs, live, addrs, mR, _, hdom, hwfO, hLift, hObjs, hRep⟩ := lkTwoZoneExt_split_ro hm
  exact ⟨LiveNatIn H, lu, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu,
    fun res regs' m' hgeom hm' hres => hQ res m'
      (by
        rcases hres with rfl | rfl
        · cases lu.isAlwaysZero <;> simp
        · exact Or.inr (Or.inr rfl))
      (hRep regs' m' hgeom hm')⟩

private theorem ib_heapReach_live {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (hAlg : LkAlgHeapInvLe M H R) {q : BitVec 64} (hr : HeapReach H (rcSupp R) q) :
    LkLiveObjAtH H q := by
  induction hr with
  | root hp => exact hAlg.2.2.2.2.2.2.2 _ hp
  | @step x y _ hedge _ =>
    rcases hedge with ⟨_, objs, sc, ⟨_, _, ⟨ox, hox, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨_, _, ⟨ox, _, hox, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
    · exact hAlg.2.1 x ox hox y (by rw [hpay]; exact hmem)
    · cases hpe
    · exact hAlg.2.1 x ox hox y (by rw [hpay]; exact hmem)
    · cases hpe

/-- Direct `lkLevelIsGeqLeSpec → v2LevelIsGeqSpec` adapter (`0` extra hypotheses!). -/
theorem v2_levelIsGeq_of_le {xs m Q X} (h : v2LevelIsGeqSpec xs m Q X) :
    lkLevelIsGeqLeSpec xs m Q X := by
  rcases xs with ⟨rt, pool, u, v, ⟨⟩⟩
  rcases h with ⟨H, ext, R, lu, lv, F, hInv, hFr, hu, huR, hv, hvR, hm, hQ⟩
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp R)) H (lkHeapReachPart H (rcSupp R)) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hcl : HeapClosed H (HeapReach H (rcSupp R)) := fun _ _ hx he => TwoZoneReach.step hx he
  have huNb : LkLevelNatsBound lu :=
    liveLevelIn_to_natsBound hSub.2.1 (liveLevelIn_mono_on hLeSub hcl huR hu)
  have hvNb : LkLevelNatsBound lv :=
    liveLevelIn_to_natsBound hSub.2.1 (liveLevelIn_mono_on hLeSub hcl hvR hv)
  have hLvl0 : UnivMpzBoundLeBase.LkAlgLevelHeapInvLe H R :=
    ⟨hInv.1.1, hInv.1.2.1, hInv.1.2.2.2.1, hInv.1.2.2.2.2.1, hInv.1.2.2.2.2.2.1,
     hInv.1.2.2.2.2.2.2.1, hInv.1.2.2.2.2.2.2.2⟩
  have hs0 : LkTempStateLe H R H (fun _ => 0) := lkTempStateLe_init hLvl0
  have hProtOf : ∀ {q}, HeapReach H (rcSupp R) q → LkProtected H H (fun _ => 0) q := fun hr =>
    Or.inl (ib_heapReach_live hInv.1 hr)
  refine ⟨H, H, R, fun _ => 0, lu, lv, ext, F, hs0, hFr, hu, hv, huNb, hvNb,
    hProtOf huR, hProtOf hvR, hm, fun res H' m' hle hs' hm' hres => ?_⟩
  have hAlg' : LkAlgHeapInvLe 0 H' R := (lkTempStateLe_to_algHeapInvLe hInv.1.2.2.1 hs').1
  have hleR : LkHeapLeOn (HeapReach H (rcSupp R)) H H' := hle.anti fun _ hr => hProtOf hr
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R) :=
    lkHeapMpzBoundWfOnReach_of_leOn hAlg'.1 hInv.1.2.1 hInv.1.2.2.2.2.2.2.2 hInv.2
      (fun _ hx => hx) hleR hAlg'.2.2.2.2.1
  exact hQ res H' m' hleR ⟨hAlg', hB'⟩
    (by
      rcases hres with rfl | rfl
      · split <;> simp
      · exact Or.inr (Or.inr rfl))
    hm'

/-- Direct `lkExprInstantiate1LeSpec → v2ExprInst1Spec` adapter (`0` extra hypotheses!). -/
theorem v2_exprInst1_of_le {xs m Q X} (h : v2ExprInst1Spec xs m Q X) :
    lkExprInstantiate1LeSpec xs m Q X := by
  rcases xs with ⟨rt, ep, vp, ⟨⟩⟩
  rcases h with ⟨H, ext, R, eE, vE, F, hInv, hFr, he, heR, hv, hvR, hm, hQ⟩
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp R)) H (lkHeapReachPart H (rcSupp R)) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hcl : HeapClosed H (HeapReach H (rcSupp R)) := fun _ _ hx he => TwoZoneReach.step hx he
  have heNb : LkExprNatsBound eE :=
    liveExprIn_to_natsBound hSub.2.1 (liveExprIn_mono_on hLeSub hcl heR he)
  have hvNb : LkExprNatsBound vE :=
    liveExprIn_to_natsBound hSub.2.1 (liveExprIn_mono_on hLeSub hcl hvR hv)
  have hMd0 : lkExprMaxSubMDataDepth eE + lkMDataDepth vE ≤ 0 := by
    have hmv := hInv.1.2.2.1 vp vE hv
    have hsub0 : ∀ (x : LkExpr) (p : BitVec 64), LiveExprIn H p x →
        lkExprMaxSubMDataDepth x = 0 := by
      intro x; induction x with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _ _; rfl
      | app f a ihf iha =>
        intro p ⟨fp, ap, _, hf, ha⟩
        simp [lkExprMaxSubMDataDepth, ihf fp hf, iha ap ha]
      | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
        intro p ⟨_, tp, bp, _, _, ht, hb⟩
        simp [lkExprMaxSubMDataDepth, iht tp ht, ihb bp hb]
      | letE _ t v b _ iht ihv ihb =>
        intro p ⟨_, tp, vp, bp, _, _, ht, hv0, hb⟩
        simp [lkExprMaxSubMDataDepth, iht tp ht, ihv vp hv0, ihb bp hb]
      | mdata _ _ _ =>
        intro p hm0; have hle0 := (hInv.1.2.2.1 p _ hm0).1
        simp only [lkMDataDepth] at hle0; omega
      | proj _ _ s ihs =>
        intro p ⟨_, _, sp, _, _, _, hs⟩
        simp [lkExprMaxSubMDataDepth, ihs sp hs]
    rw [hsub0 eE ep he]; omega
  refine ⟨0, 0, H, R, ext, eE, vE, F, Nat.le_refl 0, hMd0, hFr, hInv.1, he, hv, hm,
    fun r H' m' hsub hSt' hm' hres => ?_⟩
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hInv.1.2.2.2.2.2.2.2 hInv.2
      (fun _ hx => hx) hsub.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      have hrl := hres hr0
      have hnbR : LkExprNatsBound (eE.instantiatePure 0 [vE] false) :=
        lkExprNatsBound_instantiatePure_live heNb (fun s hs => by
          simp only [List.mem_singleton] at hs; subst hs; exact hvNb) hrl
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrl
          (hSt'.2.2.1 r _ hrl).2 hnbR)
  exact hQ r H' m' hsub ⟨hSt', hB'⟩ hres hm'

private def IbExprTreeObj (o : LkHeapObj) : Prop :=
  (∃ objs sc, o.pay = .ctor objs sc) ∨ (∃ sz cap ul d, o.pay = .string sz cap ul d) ∨
  (∃ a s d ls lc, o.pay = .mpz a s d ls lc)

private theorem ib_tzEdge_of_ctor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) {c : BitVec 64}
    (he : TwoZoneEdge H LkPersistMap.empty p c) : c ∈ objs := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · rcases he with ⟨_, os', _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
      ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'; exact hmem
    · cases hp
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'
    · cases hp
  · cases hp

private theorem ib_tzEdge_empty_leaf {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o)
    (hl : (∃ sz cap ul d, o.pay = .string sz cap ul d) ∨ (∃ a s d ls lc, o.pay = .mpz a s d ls lc))
    {c : BitVec 64} (he : TwoZoneEdge H LkPersistMap.empty p c) : False := by
  rcases he with ⟨_, _, _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
    ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
  · rw [hp] at ho'; cases ho'
    rcases hl with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hpay'; cases hpay')
  · cases hpe
  · rw [hp] at ho'; cases ho'
    rcases hl with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hpay'; cases hpay')
  · cases hpe

private theorem ib_tzReach_head {H : LkHeapMap} {R : BitVec 64 → Prop} {q : BitVec 64}
    (hr : HeapReach H R q) :
    R q ∨ ∃ r c, R r ∧ TwoZoneEdge H LkPersistMap.empty r c ∧ HeapReach H (Eq c) q := by
  induction hr with
  | root h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hRx | ⟨r, c, hRr, he1, hrc⟩
    · exact Or.inr ⟨x, y, hRx, he, TwoZoneReach.root rfl⟩
    · exact Or.inr ⟨r, c, hRr, he1, TwoZoneReach.step hrc he⟩

private theorem ib_reach_or_cases {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop} {q : BitVec 64}
    (hr : HeapReach H (fun p => R1 p ∨ R2 p) q) : HeapReach H R1 q ∨ HeapReach H R2 q := by
  induction hr with
  | root h =>
    exact h.elim (fun h1 => Or.inl (TwoZoneReach.root h1))
      (fun h2 => Or.inr (TwoZoneReach.root h2))
  | step _ he ih =>
    exact ih.elim (fun h1 => Or.inl (TwoZoneReach.step h1 he))
      (fun h2 => Or.inr (TwoZoneReach.step h2 he))

private theorem ib_isScalar_lkBox (v : BitVec 64) : isTaggedScalar (lkBox v) = true := by
  unfold isTaggedScalar lkBox
  have h1 : (((v <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    cases i with | zero => simp | succ _ => simp
  rw [h1]; decide

private theorem ib_nat_shape {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {n : Nat}
    (hn : LkNatTwoZone H LkPersistMap.empty p n) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → IbExprTreeObj o := by
  intro q o hr hq
  rcases hn with (⟨_, rfl⟩ | ⟨_, op, _, _, _, _, _, hop, _, hpay, _⟩) | ⟨_, _, _, _, hpe, _⟩
  · rcases ib_tzReach_head hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf _ o hq).2; rw [ib_isScalar_lkBox] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [ib_isScalar_lkBox] at hns; cases hns)
  · rcases ib_tzReach_head hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; exact Or.inr (Or.inr ⟨_, _, _, _, _, hpay⟩)
    · exact False.elim (ib_tzEdge_empty_leaf hop (Or.inr ⟨_, _, _, _, _, hpay⟩) he)
  · cases hpe

private theorem ib_str_shape {H : LkHeapMap} {p : BitVec 64} {s : List UInt8}
    (hs : LkStringRealizes H LkPersistMap.empty p s) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → IbExprTreeObj o := by
  intro q o hr hq
  rcases hs with ⟨_, _, _, ⟨op, _, _, _, hop, _, hpay, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
  · rcases ib_tzReach_head hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; exact Or.inr (Or.inl ⟨_, _, _, _, hpay⟩)
    · exact False.elim (ib_tzEdge_empty_leaf hop (Or.inl ⟨_, _, _, _, hpay⟩) he)
  · cases hpe

private theorem ib_name_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IbExprTreeObj o := by
  intro p nm hnm; induction nm generalizing p with
  | anonymous =>
    intro q o hr hq
    have hp1 : p = 1#64 := hnm
    subst hp1
    rcases ib_tzReach_head hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf _ o hq).2; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;> cases hns
  | str pre s ih =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he) with rfl | hm2
      · exact ih hpre q o hrc hq
      · rcases List.mem_cons.mp hm2 with rfl | hm3
        · exact ib_str_shape hs q o hrc hq
        · cases hm3
  | num pre n ih =>
    rcases hnm with ⟨pp, np, hc, hpre, hn⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he) with rfl | hm2
      · exact ih hpre q o hrc hq
      · rcases List.mem_cons.mp hm2 with rfl | hm3
        · exact ib_nat_shape hwf hn q o hrc hq
        · cases hm3

private theorem ib_level_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {u : LkLevel}, LiveLevelIn H p u →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IbExprTreeObj o := by
  intro p u hu; induction u generalizing p with
  | zero =>
    intro q o hr hq
    have hp1 : p = 1#64 := hu
    subst hp1
    rcases ib_tzReach_head hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;> cases hns
  | succ u ih =>
    rcases hu with ⟨up, hc, hu1⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hcEq := List.mem_singleton.mp (ib_tzEdge_of_ctor hc he); subst hcEq
      exact ih hu1 q o hrc hq
  | max u v ihu ihv | imax u v ihu ihv =>
    rcases hu with ⟨up, vp, hc, hu1, hv1⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he) with rfl | hm2
      · exact ihu hu1 q o hrc hq
      · have hcEq := List.mem_singleton.mp hm2; subst hcEq; exact ihv hv1 q o hrc hq
  | param nm | mvar nm =>
    rcases hu with ⟨np, hc, hnm⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hcEq := List.mem_singleton.mp (ib_tzEdge_of_ctor hc he); subst hcEq
      exact ib_name_shape hwf hnm q o hrc hq

private theorem ib_levels_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {us : List LkLevel}, LiveLevelsIn H p us →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IbExprTreeObj o := by
  intro p us hus; induction us generalizing p with
  | nil =>
    intro q o hr hq; have hp1 : p = 1#64 := hus; subst hp1
    rcases ib_tzReach_head hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf _ o hq).2; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;> cases hns
  | cons u us ih =>
    rcases hus with ⟨up, tp, hc, hu, ht⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he) with rfl | hm2
      · exact ib_level_shape hwf hu q o hrc hq
      · have hcEq := List.mem_singleton.mp hm2; subst hcEq; exact ih ht q o hrc hq

private theorem ib_expr_shape {H : LkHeapMap} (hwf : LkHeapWf H)
    (hMdAll : ∀ q x, LiveExprIn H q x → lkMDataDepth x ≤ 0) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IbExprTreeObj o := by
  intro p e he; induction e generalizing p with
  | bvar _ =>
    rcases he with ⟨np, hc, hn⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hcEq := List.mem_singleton.mp (ib_tzEdge_of_ctor hc he1); subst hcEq
      exact ib_nat_shape hwf hn.1 q o hrc hq
  | fvar _ | mvar _ =>
    rcases he with ⟨np, hc, hnm⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hcEq := List.mem_singleton.mp (ib_tzEdge_of_ctor hc he1); subst hcEq
      exact ib_name_shape hwf hnm q o hrc hq
  | sort _ =>
    rcases he with ⟨up, hc, hu⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hcEq := List.mem_singleton.mp (ib_tzEdge_of_ctor hc he1); subst hcEq
      exact ib_level_shape hwf hu.1 q o hrc hq
  | const _ _ =>
    rcases he with ⟨np, up, hc, hnm, hus⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he1) with rfl | hm2
      · exact ib_name_shape hwf hnm q o hrc hq
      · have hcEq := List.mem_singleton.mp hm2; subst hcEq
        exact ib_levels_shape hwf hus.1 q o hrc hq
  | app _ _ ihf iha =>
    rcases he with ⟨fp, ap, hc, hf, ha⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he1) with rfl | hm2
      · exact ihf hf q o hrc hq
      · have hcEq := List.mem_singleton.mp hm2; subst hcEq; exact iha ha q o hrc hq
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    rcases he with ⟨np, tp, bp, hc, hnm, ht, hb⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he1) with rfl | hm2
      · exact ib_name_shape hwf hnm q o hrc hq
      · rcases List.mem_cons.mp hm2 with rfl | hm3
        · exact iht ht q o hrc hq
        · have hcEq := List.mem_singleton.mp hm3; subst hcEq; exact ihb hb q o hrc hq
  | letE _ _ _ _ _ iht ihv ihb =>
    rcases he with ⟨np, tp, vp, bp, hc, hnm, ht, hv, hb⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he1) with rfl | hm2
      · exact ib_name_shape hwf hnm q o hrc hq
      · rcases List.mem_cons.mp hm2 with rfl | hm3
        · exact iht ht q o hrc hq
        · rcases List.mem_cons.mp hm3 with rfl | hm4
          · exact ihv hv q o hrc hq
          · have hcEq := List.mem_singleton.mp hm4; subst hcEq
            exact ihb hb q o hrc hq
  | lit l =>
    rcases he with ⟨lp, hc, hl⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hcEq := List.mem_singleton.mp (ib_tzEdge_of_ctor hc he1); subst hcEq
      cases l with
      | natVal _ =>
        rcases hl with ⟨np, hcl, hn⟩
        rcases ib_tzReach_head hrc with rfl | ⟨_, c2, rfl, he2, hrc2⟩
        · rcases hcl with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
          · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
          · cases hpe
        · have hcEq2 := List.mem_singleton.mp (ib_tzEdge_of_ctor hcl he2); subst hcEq2
          exact ib_nat_shape hwf hn q o hrc2 hq
      | strVal _ =>
        rcases hl with ⟨sp, hcl, hs⟩
        rcases ib_tzReach_head hrc with rfl | ⟨_, c2, rfl, he2, hrc2⟩
        · rcases hcl with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
          · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
          · cases hpe
        · have hcEq2 := List.mem_singleton.mp (ib_tzEdge_of_ctor hcl he2); subst hcEq2
          exact ib_str_shape hs q o hrc2 hq
  | mdata _ _ _ =>
    have h0 := hMdAll p _ he; simp only [lkMDataDepth] at h0; omega
  | proj _ _ _ ihs =>
    rcases he with ⟨np, ip, sp, hc, hnm, hi, hs⟩; intro q o hr hq
    rcases ib_tzReach_head hr with rfl | ⟨_, c, rfl, he1, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · rcases List.mem_cons.mp (ib_tzEdge_of_ctor hc he1) with rfl | hm2
      · exact ib_name_shape hwf hnm q o hrc hq
      · rcases List.mem_cons.mp hm2 with rfl | hm3
        · exact ib_nat_shape hwf hi q o hrc hq
        · have hcEq := List.mem_singleton.mp hm3; subst hcEq; exact ihs hs q o hrc hq

/-- Direct `lkExprEqvHeapSpec → v2ExprEqvSpec` adapter (`0` extra hypotheses!). -/
theorem v2_exprEqv_of_heap {xs m Q X} (h : v2ExprEqvSpec xs m Q X) :
    lkExprEqvHeapSpec xs m Q X := by
  classical
  rcases xs with ⟨rt, pool, a, b, ⟨⟩⟩
  rcases h with ⟨H, ext, R, aE, bE, F, hInv, _, ha, haR, hb, hbR, hm, hQ⟩
  have hSub := v2HeapInv_strictSub hInv
  let H_sub := lkHeapReachPart H (rcSupp R)
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp R)) H H_sub :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hclR : HeapClosed H (HeapReach H (rcSupp R)) := fun _ _ hx he => TwoZoneReach.step hx he
  have haS : LiveExprIn H_sub a aE := liveExprIn_mono_on hLeSub hclR haR ha
  have hbS : LiveExprIn H_sub b bE := liveExprIn_mono_on hLeSub hclR hbR hb
  let H_ab := lkHeapReachPart H_sub (fun q => q = a ∨ q = b)
  have hSubAbS : ∀ p o, H_ab p = some o → H_sub p = some o := fun p o hp => by
    unfold H_ab lkHeapReachPart at hp
    split at hp
    · exact hp
    · cases hp
  have hSubAbH : ∀ p o, H_ab p = some o → H p = some o := fun p o hp =>
    hSub.1 p o (hSubAbS p o hp)
  have hmpzAb : LkHeapMpzBoundWf H_ab := fun p o a0 s d ls c hp hpay =>
    hSub.2.1 p o a0 s d ls c (hSubAbS p o hp) hpay
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hInv.1.1 hSubAbH hmpzAb hm
  have hwfS : LkHeapWf H_sub := fun p o hp => hInv.1.1 p o (hSub.1 p o hp)
  have hMdS : ∀ q x, LiveExprIn H_sub q x → lkMDataDepth x ≤ 0 := fun q x hx =>
    (hInv.1.2.2.1 q x (liveExprIn_mono (lkHeapStrictSub_le hSub) hx)).1
  have hndAb : LkHeapNoDanglingH H_ab := by
    intro q o hq c hc
    have hq0 := hq; unfold H_ab lkHeapReachPart at hq0
    by_cases hrq : HeapReach H_sub (fun p => p = a ∨ p = b) q
    · rw [ite_eq_left hrq] at hq0
      have hshape : IbExprTreeObj o := by
        rcases ib_reach_or_cases hrq with hra | hrb
        · exact ib_expr_shape hwfS hMdS haS q o
            (heapReach_mono_roots (fun _ h => h.symm) hra) hq0
        · exact ib_expr_shape hwfS hMdS hbS q o
            (heapReach_mono_roots (fun _ h => h.symm) hrb) hq0
      rcases hshape with ⟨objs, sc, hpay⟩ | ⟨_, _, _, _, hpay⟩ | ⟨_, _, _, _, _, hpay⟩
      · rw [hpay] at hc; dsimp only [LkObjPayload.children] at hc
        rcases hInv.1.2.1 q o (hSub.1 q o hq0) c (by rw [hpay]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · have hwfq := hwfOH q o hq; rw [hpay] at hwfq
          have hedgeH : TwoZoneEdge H LkPersistMap.empty q c :=
            Or.inl ⟨o.hdr.tag.toNat, objs, sc,
              ⟨(hInv.1.1 q o (hSub.1 q o hq0)).1, (hInv.1.1 q o (hSub.1 q o hq0)).2,
               Or.inl ⟨o, hSub.1 q o hq0, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
          have hocS : H_sub c = some oc := hSub.2.2.1 q o hq0 c hedgeH oc hoc
          have hedgeS : TwoZoneEdge H_sub LkPersistMap.empty q c :=
            Or.inl ⟨o.hdr.tag.toNat, objs, sc,
              ⟨(hwfS q o hq0).1, (hwfS q o hq0).2, Or.inl ⟨o, hq0, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
          have hrc : HeapReach H_sub (fun p => p = a ∨ p = b) c := TwoZoneReach.step hrq hedgeS
          exact Or.inr (Or.inr
            ⟨oc, by unfold H_ab lkHeapReachPart; rw [ite_eq_left hrc]; exact hocS⟩)
      · rw [hpay] at hc; cases hc
      · rw [hpay] at hc; cases hc
    · rw [ite_eq_right hrq] at hq0; cases hq0
  have hleAb : LkHeapLeOn (HeapReach H_sub (fun q => q = a ∨ q = b)) H_sub H_ab :=
    fun p o hp ho => ⟨o, by unfold H_ab lkHeapReachPart; rw [ite_eq_left hp]; exact ho,
      rfl, rfl, rfl, rfl⟩
  have hclAb : HeapClosed H_sub (HeapReach H_sub (fun q => q = a ∨ q = b)) :=
    fun _ _ hx he => TwoZoneReach.step hx he
  have hAbLeH : H_ab ⊆_heap H := fun p o _ hp => ⟨o, hSubAbH p o hp, rfl, rfl, rfl, rfl⟩
  have hTcWf : UnivTcCicRuntimeWpCore.LkHeapTcWf 0 H_ab :=
    ⟨hmpzAb, hndAb, fun p e he => hInv.1.2.2.1 p e (liveExprIn_mono hAbLeH he)⟩
  refine ⟨0, H_ab, addrsH, Fsub, aE, bE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, hTcWf,
    hmMH, hmSub, liveExprIn_mono_on hleAb hclAb (TwoZoneReach.root (Or.inl rfl)) haS,
    liveExprIn_mono_on hleAb hclAb (TwoZoneReach.root (Or.inr rfl)) hbS,
    fun res regs' m' _ hm' hres => hQ res m'
      (by
        rcases hres with rfl | rfl
        · cases aE.eqv bE <;> simp
        · exact Or.inr (Or.inr rfl))
      (hRep regs' m' hm')⟩

/-! ## 3. Honest Kernel-Verified Refutation of MR 159's `v2CtorValSetUnsafeSpec` -/

/-- **Kernel-Verified Mathematical Obstruction in MR 159's `v2CtorValSetUnsafeSpec`:**
for ANY shared (`R = bagSingle o`) safe `LkConstructorVal` (`cv.isUnsafe = false`) at `o ≠ 0#64`,
the exact byte-store performed by `lk_ctor_val_set_unsafe(o, 1#32)` (`storeMem m i8 (o + 48#64)
1#8`) CANNOT simultaneously satisfy `LkHeapLeOn (HeapReach H (rcSupp (bagSingle o))) H H'` and
`(LkTwoZoneExtInv rt H' .empty ext ⋆ F) m'`: mutating byte `o + 48#64` from `0#8` to `1#8`
contradicts payload preservation on `o ∈ HeapReach H (rcSupp (bagSingle o))`!
Thus `v2CtorValSetUnsafeSpec` (and analogously `v2InductValFinishSpec` and `v2RecValFinishSpec`)
requires uniqueness (`o ∉ HeapReach H (rcSupp R)`) in the `P4-CacheWf` MR 159 follow-up. -/
theorem v2CtorValSetUnsafeSpec_shared_store_false
    {rt o : BitVec 64} {H H' : LkHeapMap} {ext : AllocMap} {cv : LkConstructorVal}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hSafe : cv.isUnsafe = false)
    (hCv : LkConstructorVal.Realizes H LkPersistMap.empty cv o)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr o) (bagSingle o)))
    (hInv' : v2HeapInv H' (bagAdd (v2BagOfOptPtr o) (bagSingle o)))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagSingle o))) H H')
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) (storeMem m i8 (o + 48#64) 1#8)) :
    False := by
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  have hinvL' : LkLiveHeapInv rt H' (storeMem m i8 (o + 48#64) 1#8) :=
    lkTwoZoneExt_to_liveHeapInv hm' hInv'.1.2.2.2.2.2.1
  rcases hCv with ⟨cvp, indp, cidxp, npp, nfp, hc, _, _, _, _, _⟩
  rw [hSafe] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  have hoReach : HeapReach H (rcSupp (bagSingle o)) o :=
    TwoZoneReach.root (by unfold rcSupp bagSingle; simp)
  have hc' : LkTwoZoneCtor H' LkPersistMap.empty o 0 [cvp, indp, cidxp, npp, nfp] [0] :=
    lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hoReach hc
  obtain ⟨hdr, R0, _, _, _, hmC⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvL hc
  obtain ⟨hdr', R0', _, _, _, hmC'⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvL' hc'
  have h48 : o + BitVec.ofNat 64 (8 + [cvp, indp, cidxp, npp, nfp].length * 8) = o + 48#64 := rfl
  have hBy : bytes (o + 48#64) [0] = cell (t := i8) (o + 48#64) 0#8 := by
    unfold bytes cell; rfl
  rw [h48, hBy] at hmC hmC'
  have hLoad0 : loadVal (storeMem m i8 (o + 48#64) 1#8) i8 (o + 48#64) = some 0#8 :=
    loadVal_cell (by decide) (by fperm hmC' : (cell (t := i8) (o + 48#64) 0#8 ⋆ _) _)
  have hCell0 : (cell (t := i8) (o + 48#64) 0#8 ⋆
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆
       array64 (o + 8#64) [cvp, indp, cidxp, npp, nfp] ⋆ R0)) m := by fperm hmC
  have hLoad1 : loadVal (storeMem m i8 (o + 48#64) 1#8) i8 (o + 48#64) = some 1#8 :=
    loadVal_cell (by decide) (store_cell (t := i8) 1#8 (by decide) hCell0).2
  rw [hLoad0] at hLoad1
  have hEq : (0#8 : BitVec 8) = 1#8 := Option.some.inj hLoad1
  exact absurd hEq (by decide)

end

#assert_std3 v2_lctxDestroy_of_ext
#assert_std3 v2_ngenDestroy_of_ext
#assert_std3 lkTcDestroyFullExtSpec
#assert_std3 lk_tc_destroy_fullExt_wp
#assert_std3 v2_tcDestroy_of_fullExt
#assert_std3 v2_listCons_of_ext
#assert_std3 v2_exprMkSort_of_ext
#assert_std3 v2_exprMkConst_of_ext
#assert_std3 v2_levelIsNeverZero_of_core
#assert_std3 v2_levelNormToZero_of_core
#assert_std3 v2_levelIsGeq_of_le
#assert_std3 v2_exprInst1_of_le
#assert_std3 v2_exprEqv_of_heap
#assert_std3 v2CtorValSetUnsafeSpec_shared_store_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
