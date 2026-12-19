/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 `SfZeroAlgRemExt` Elimination: Foundation, Tag-Disjoint Alloc, & Verbatim Discharges
(`SingleFile/UnivTcRemExtKillBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation for Wave-E5 Worker
`SF-E5-RemExtKill`:

1. **Tag-Disjoint DFS Expression Allocation (`LkDfsExprAlloc H0 H`) & `LkHeapSubEq`:**
   - Captures the exact property that every fresh heap object allocated by `lk_expr_abstract`,
     `lk_expr_shift_loose_bvars_core`, `lk_expr_lower_loose_bvars`, and `lk_expr_instantiate*`
     has tag/other/scalar-size strictly inside `{bvar(sc=8), app, lam, forallE, letE, mdata, proj}`
     — 100% disjoint from `.fvar` (`tag=1`), `LocalCtx` cons nodes (`tag=0, other=2`), `LkLevel`
     nodes, `LkConstantInfo` nodes (`sc=[]`), `List LkLevel` cons nodes, and MPZ bigints!
   - Proves immediate preservation of `LkHeapFVarsFreshForGen ng H'` (unblocking general
     `Dom := fun _ => True` `LkAlgExprBindCallees` on `SfAlgLctxStateAt`!), backwards
     `LiveVLCtxChainWfCastB` (`hLc` & `hLu`), `LkHeapLevelSizeWf`, `cinfo_levels_wf`, and
     `lvls_offset_lt`!
2. **Subheap-Tracking Exact-RC `lk_dec` (`lkAlgRc_dec_pin_sub`) & `lkTwoZoneExt_realloc_buf_max`:**
   - Exposes `LkHeapSubEq H' H` across `lk_dec` (preserving `LkDfsExprAlloc` across every OOM and
     pointer-sharing `lk_dec`!) and full `newCap ≤ max oldCap (allocCap newSz)` plus
     `MultiHeapInv`-derived `16 ≤ oldCap` across `c0_mheap_realloc` on `LkTwoZoneExtInv`!
3. **Exact-RC Stealing Ctor & `apply_rev_args` Wrappers on `LkTwoZoneExtInv` + `LkAlgRcState`:**
   - `lkAlgRc_expr_mk_bvar_alloc` (returning BOTH `LkHeapPin` AND `LkDfsExprAlloc`!),
   - `lkAlgRc_lit_mk_nat`, `lkAlgRc_expr_mk_lit`, `lkAlgRc_expr_mk_const`, `lkAlgRc_level_mk_succ`,
     `lkAlgRc_expr_mk_sort`, `lkAlgRc_list_cons`, `lkAlgRc_apply_rev_args` (`0` `Γrem`!).
4. **FIVE New `0`-`Γrem` Verbatim Discharges Directly on Unmodified `SfAssemblyInvH` (`0` Extra
   Hyps!) + Typed `isBoolTrue`:**
   - `sfRemExtKill_nameIsNatOp_ok` (`SfZeroAlgWhnfRemExt.nameIsNatOp_ok`, all 16 opcodes!),
   - `sfRemExtKill_lctxValidateFvars_struct_ok` (`SfAssemblyStructAlgExt.lctxValidateFvars_ok`),
   - `sfRemExtKill_validateFvars_infer_ok` (`SfAssemblyInferAlgExt.validateFvars_ok`),
   - `sfRemExtKill_u64VecAlloc_grow_struct_ok` (`SfAssemblyStructAlgExt.u64VecAlloc_grow_ok`),
   - `sfRemExtKill_u64VecAlloc_grow_infer_ok` (`SfAssemblyInferAlgExt.u64VecAlloc_grow_ok`),
   - `sfRemExtKill_isBoolTrue_typed_ok` (typed `lk_tc_is_bool_true` on unmodified `SfAssemblyInvH`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge (isTaggedScalar_lkBox lkBox_unbox_small)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters (lkLitHashAt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf LkDecNonFreeAt lkHeapTcWf_decSharedAt lkObjCsSzWf_decSharedAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkExprConstData_eq_data lkExprLitData_eq_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcAcc LkRcInv rcAdd1 rcFull rcSupp lkInDeg rc_le_add1 rcSupp_sub_add1 rcAdd1_self_pos
   heapReach_mono_root heapReach_of_heapLeOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_weaken_R lkRcAcc_dec_shared
   lkRcAcc_drop_oom_safe lkLiveHeapInv_ctor_hdr_field)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  (TcFrame u64VecFrame objVecFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (TcFrameOps u64VecFrameF objVecFrameF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (ListRel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2 (lkExprNoFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs (allocMapAdd)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (lkAlg_liveName_isStr1 lkAlg_liveStr_eqU64Le)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase hiding rcAddList
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
  (multiHeapInv_live_disjoint)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcRemExtKillBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Tag-Disjoint DFS Expression Allocation (`LkDfsExprAlloc`) & `LkHeapSubEq` -/

/-- Exact subheap relation preserving payload and non-RC header metadata (satisfied by every
`lk_inc`, `lk_dec`, and non-allocating step!). -/
@[expose] def LkHeapSubEq (H' H : LkHeapMap) : Prop :=
  ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
    o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧ o'.hdr.csSz = o0.hdr.csSz

theorem lkHeapSubEq_refl (H : LkHeapMap) : LkHeapSubEq H H :=
  fun _ o h => ⟨o, h, rfl, rfl, rfl, rfl⟩

theorem lkHeapSubEq_trans {H2 H1 H0 : LkHeapMap}
    (h21 : LkHeapSubEq H2 H1) (h10 : LkHeapSubEq H1 H0) : LkHeapSubEq H2 H0 := fun p o2 hp2 =>
  let ⟨o1, hp1, a1, b1, c1, d1⟩ := h21 p o2 hp2
  let ⟨o0, hp0, a0, b0, c0, d0⟩ := h10 p o1 hp1
  ⟨o0, hp0, a1.trans a0, b1.trans b0, c1.trans c0, d1.trans d0⟩

theorem lkHeapSubEq_to_le {H' H : LkHeapMap} (h : LkHeapSubEq H' H) : H' ⊆_heap H :=
  fun p o' _ hp =>
    let ⟨o0, ho0, hp1, ht1, ho1, hcs1⟩ := h p o' hp
    ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩

theorem lkHeapSubEq_incAtN (H : LkHeapMap) (x : BitVec 64) : LkHeapSubEq (H.incAtN x 1) H := by
  intro p o' hp; unfold LkHeapMap.incAtN at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact ⟨o', hp, rfl, rfl, rfl, rfl⟩
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hf : (lkIncRcN ox.hdr 1).tag = ox.hdr.tag ∧ (lkIncRcN ox.hdr 1).other = ox.hdr.other ∧
          (lkIncRcN ox.hdr 1).csSz = ox.hdr.csSz := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨ox, hx, rfl, hf.1, hf.2.1, hf.2.2⟩
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact ⟨o', hp, rfl, rfl, rfl, rfl⟩

theorem lkHeapSubEq_decSharedAt (H : LkHeapMap) (x : BitVec 64) :
    LkHeapSubEq (H.decSharedAt x) H := by
  intro p o' hp; unfold LkHeapMap.decSharedAt at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact ⟨o', hp, rfl, rfl, rfl, rfl⟩
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hf : (lkDecRc1 ox.hdr).tag = ox.hdr.tag ∧ (lkDecRc1 ox.hdr).other = ox.hdr.other ∧
          (lkDecRc1 ox.hdr).csSz = ox.hdr.csSz := by
        unfold lkDecRc1; split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨ox, hx, rfl, hf.1, hf.2.1, hf.2.2⟩
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact ⟨o', hp, rfl, rfl, rfl, rfl⟩

/-- Predicate for a freshly allocated DFS expression constructor object (`bvar(sc=8)`, `app`,
`lam`, `forallE`, `letE`, `mdata`, `proj`) — strictly disjoint from `.fvar` (`tag=1`), `LocalCtx`
cons (`tag=0, other=2`), `LkLevel`, `LkConstantInfo` (`sc=[]`), `List LkLevel`, and MPZ! -/
@[expose] def LkDfsExprTagOk (o : LkHeapObj) : Prop :=
  (o.hdr.tag = 0#8 ∧ o.hdr.other = 1#8 ∧ ∃ ip d, o.pay = .ctor [ip] (scalarToBytes i64 d)) ∨
  (o.hdr.tag = 5#8 ∧ o.hdr.other = 2#8) ∨
  (o.hdr.tag = 6#8 ∧ o.hdr.other = 3#8) ∨
  (o.hdr.tag = 7#8 ∧ o.hdr.other = 3#8) ∨
  (o.hdr.tag = 8#8 ∧ o.hdr.other = 4#8) ∨
  (o.hdr.tag = 10#8 ∧ o.hdr.other = 2#8) ∨
  (o.hdr.tag = 11#8 ∧ o.hdr.other = 3#8)

/-- Every object in `H` that was NOT already in `H0` satisfies `LkDfsExprTagOk`! -/
@[expose] def LkDfsExprAlloc (H0 H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → H0 p = none → LkDfsExprTagOk o

theorem lkDfsExprAlloc_refl (H : LkHeapMap) : LkDfsExprAlloc H H :=
  fun _ _ hp hnone => by rw [hp] at hnone; cases hnone

theorem lkDfsExprAlloc_trans {H0 H1 H2 : LkHeapMap}
    (h01 : LkDfsExprAlloc H0 H1) (h12 : LkDfsExprAlloc H1 H2) (hle12 : H1 ⊆_heap H2) :
    LkDfsExprAlloc H0 H2 := fun p o2 hp2 h0none => by
  cases h1 : H1 p with
  | none => exact h12 p o2 hp2 h1
  | some o1 =>
    obtain ⟨o2', hp2', hpay, htag, hoth, _⟩ := hle12 p o1 trivial h1
    rw [hp2] at hp2'; cases hp2'
    have hok := h01 p o1 h1 h0none
    unfold LkDfsExprTagOk at hok ⊢
    rw [htag, hoth, hpay]; exact hok

theorem lkDfsExprAlloc_of_sub {H0 H1 H2 : LkHeapMap}
    (h01 : LkDfsExprAlloc H0 H1) (hsub : LkHeapSubEq H2 H1) : LkDfsExprAlloc H0 H2 :=
  fun p o2 hp2 h0none => by
    obtain ⟨o1, hp1, hpay, htag, hoth, _⟩ := hsub p o2 hp2
    have hok := h01 p o1 hp1 h0none
    unfold LkDfsExprTagOk at hok ⊢
    rw [htag, hoth, hpay]; exact hok

theorem lkDfsExprAlloc_incAtN {H0 H : LkHeapMap} (x : BitVec 64)
    (h : LkDfsExprAlloc H0 H) : LkDfsExprAlloc H0 (H.incAtN x 1) :=
  lkDfsExprAlloc_of_sub h (lkHeapSubEq_incAtN H x)

theorem lkDfsExprAlloc_decSharedAt {H0 H : LkHeapMap} (x : BitVec 64)
    (h : LkDfsExprAlloc H0 H) : LkDfsExprAlloc H0 (H.decSharedAt x) :=
  lkDfsExprAlloc_of_sub h (lkHeapSubEq_decSharedAt H x)

theorem lkDfsExprAlloc_insert_fresh {H0 H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (h : LkDfsExprAlloc H0 H) (hok : LkDfsExprTagOk eo) :
    LkDfsExprAlloc H0 (H.insert p eo) := fun q o hq h0none => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
    subst hq; exact hok
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact h q o hq h0none

theorem lkHeapLeOn_back_of_le {H0 H : LkHeapMap} (hwf : LkHeapWf H) (hle : H0 ⊆_heap H) :
    LkHeapLeOn (LkLiveObjAtH H0) H H0 := fun q o hq ho => by
  rcases hq with rfl | hsc | ⟨o0, ho0⟩
  · exact False.elim ((hwf 0#64 o ho).1 rfl)
  · rw [(hwf q o ho).2] at hsc; cases hsc
  · obtain ⟨o', ho', hpay, htag, hoth, hcs⟩ := hle q o0 trivial ho0
    rw [ho] at ho'; cases ho'
    exact ⟨o0, ho0, hpay.symm, htag.symm, hoth.symm, hcs.symm⟩

theorem heapClosed_old_of_le {H0 H : LkHeapMap} (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H) :
    HeapClosed H (LkLiveObjAtH H0) := fun q c hq hch => by
  rcases hq with rfl | hsc | ⟨o0, ho0⟩
  · rcases hch with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact absurd rfl h0
  · rcases hch with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
      (rw [hsc] at hns; cases hns)
  · obtain ⟨o1, ho1, hpay1, _, _, _⟩ := hle q o0 trivial ho0
    rcases hch with ⟨_, objs, sc, ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp0, _⟩⟩, hmem⟩ |
        ⟨_, ⟨_, _, ⟨o2, _, ho2, _, hp2⟩ | ⟨_, _, _, hp0, _⟩⟩, hmem⟩
    · rw [ho1] at ho2; cases ho2; exact hnd0 q o0 ho0 c (by rw [← hpay1, hp2]; exact hmem)
    · cases hp0
    · rw [ho1] at ho2; cases ho2; exact hnd0 q o0 ho0 c (by rw [← hpay1, hp2]; exact hmem)
    · cases hp0

private theorem liveObjAtH0_of_ctor_not_dfsTag {H0 H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (halloc : LkDfsExprAlloc H0 H)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hdisj : ∀ o, LkDfsExprTagOk o →
      ¬ (o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧ o.pay = .ctor objs sc)) :
    LkLiveObjAtH H0 p := by
  rcases hc with ⟨_, _, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
  · cases h0 : H0 p with
    | some o0 => exact Or.inr (Or.inr ⟨o0, h0⟩)
    | none => exact False.elim (hdisj o (halloc p o ho h0) ⟨ht, hoth, hpay⟩)
  · cases hp0

/-- Every `.fvar` in `H` already existed in `H0` under `LkDfsExprAlloc H0 H`! -/
theorem liveExprIn_fvar_back_of_dfsAlloc {H0 H : LkHeapMap} {p : BitVec 64} {fid : LkName}
    (hwf : LkHeapWf H) (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H)
    (halloc : LkDfsExprAlloc H0 H) (hfv : LiveExprIn H p (.fvar fid)) :
    LiveExprIn H0 p (.fvar fid) := by
  rcases hfv with ⟨fidp, hc, hfid⟩
  have hlive0 : LkLiveObjAtH H0 p :=
    liveObjAtH0_of_ctor_not_dfsTag halloc hc fun o hok ⟨ht, _⟩ => by
    rcases hok with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      (simp [h] at ht)
  exact liveExprIn_mono_on (lkHeapLeOn_back_of_le hwf hle) (heapClosed_old_of_le hnd0 hle) hlive0
    ⟨fidp, hc, hfid⟩

/-- **Exact `LkHeapFVarsFreshForGen` Preservation (`lkHeapFVarsFreshForGen_of_dfsAlloc`):**
if `H0 ⊆_heap H` and `LkDfsExprAlloc H0 H`, then NO expression in `H` can contain a future
generated fvar from `ng`! -/
theorem lkHeapFVarsFreshForGen_of_dfsAlloc {ng : LkNameGenModel} {H0 H : LkHeapMap}
    (hwf : LkHeapWf H) (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H)
    (halloc : LkDfsExprAlloc H0 H) (hfr0 : LkHeapFVarsFreshForGen ng H0) :
    LkHeapFVarsFreshForGen ng H := by
  intro p eE he k
  induction eE generalizing p with
  | fvar fid =>
    exact hfr0 p (.fvar fid) (liveExprIn_fvar_back_of_dfsAlloc hwf hnd0 hle halloc he) k
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial
  | app f a ihf iha =>
    rcases he with ⟨fp, ap, _, hf, ha⟩; exact ⟨ihf fp hf, iha ap ha⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    rcases he with ⟨_, tp, bp, _, _, ht, hb⟩; exact ⟨iht tp ht, ihb bp hb⟩
  | letE _ t v b _ iht ihv ihb =>
    rcases he with ⟨_, tp, vp, bp, _, _, ht, hv, hb⟩; exact ⟨iht tp ht, ihv vp hv, ihb bp hb⟩
  | mdata _ ch ih => rcases he with ⟨_, cp, _, _, hch⟩; exact ih cp hch
  | proj _ _ ch ih => rcases he with ⟨_, _, cp, _, _, _, hch⟩; exact ih cp hch

/-- **Exact Backwards `LiveVLCtxChainWfCastB` Preservation (`hLc` & `hLu`!)** under
`LkDfsExprAlloc H0 H`! -/
theorem liveVLCtxChainWfCastB_back_of_dfsAlloc {InBound bud env oc lkenv lps v}
    {H0 H : LkHeapMap} (hwf : LkHeapWf H) (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H)
    (halloc : LkDfsExprAlloc H0 H) {es : List (Option LkName × VLocalDecl)} {p : BitVec 64}
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es) :
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H0 p es := by
  have hlive0 : LkLiveObjAtH H0 p := by
    cases es with
    | nil => rw [hch]; exact Or.inr (Or.inl (by decide))
    | cons entry _ =>
      rcases entry with ⟨_, decl⟩
      have hC : ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc := by
        cases decl with
        | vlam _ =>
          rcases hch with ⟨dp, np, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact ⟨dp, np, _, hc⟩
        | vlet _ _ =>
          rcases hch with ⟨dp, np, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact ⟨dp, np, _, hc⟩
      obtain ⟨dp, np, sc, hc⟩ := hC
      exact liveObjAtH0_of_ctor_not_dfsTag halloc hc fun o hok ⟨ht, hoth, _⟩ => by
        rcases hok with ⟨_, ho1, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp [ho1] at hoth
        all_goals (simp [h] at ht)
  exact liveVLCtxChainWfCastB_mono_on (lkHeapLeOn_back_of_le hwf hle)
    (heapClosed_old_of_le hnd0 hle) hlive0 hch

theorem liveLevelIn_back_of_dfsAlloc {H0 H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hwf : LkHeapWf H) (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H)
    (halloc : LkDfsExprAlloc H0 H) (hu : LiveLevelIn H p u) : LiveLevelIn H0 p u := by
  cases u with
  | zero => exact hu
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, hc, _⟩
    have hl0 : LkLiveObjAtH H0 p :=
      liveObjAtH0_of_ctor_not_dfsTag halloc hc fun o hok ⟨ht, hoth, _⟩ => by
      rcases hok with ⟨h, _⟩ | ⟨_, ho2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · simp [h] at ht
      · simp [ho2] at hoth
      all_goals (simp [h] at ht)
    exact liveLevelIn_mono_on (lkHeapLeOn_back_of_le hwf hle) (heapClosed_old_of_le hnd0 hle) hl0
      ⟨_, hc, ‹_›⟩
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, hc, _⟩
    have hl0 : LkLiveObjAtH H0 p := liveObjAtH0_of_ctor_not_dfsTag halloc hc fun o hok ⟨ht, _⟩ => by
      rcases hok with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        (simp [h] at ht)
    exact liveLevelIn_mono_on (lkHeapLeOn_back_of_le hwf hle) (heapClosed_old_of_le hnd0 hle) hl0
      ⟨_, _, hc, ‹_›⟩

theorem liveCInfoIn_back_of_dfsAlloc {H0 H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (hwf : LkHeapWf H) (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H)
    (halloc : LkDfsExprAlloc H0 H) (hci : LiveCInfoIn H p ci) : LiveCInfoIn H0 p ci := by
  have hl0 : LkLiveObjAtH H0 p := by
    have hC : ∃ t vp, LkTwoZoneCtor H LkPersistMap.empty p t [vp] [] := by
      cases ci <;> (rcases hci with ⟨vp, hc, _⟩; exact ⟨_, vp, hc⟩)
    obtain ⟨t, vp, hc⟩ := hC
    exact liveObjAtH0_of_ctor_not_dfsTag halloc hc fun o hok ⟨_, hoth, hpay⟩ => by
      rcases hok with ⟨_, _, ip, d, hpay0⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ |
          ⟨_, ho⟩ | ⟨_, ho⟩
      · rw [hpay0] at hpay; injection hpay with _ hsc
        have hlen := congrArg List.length hsc
        rw [scalarToBytes_length] at hlen; cases hlen
      all_goals (simp [ho] at hoth)
  exact liveCInfoIn_mono_on (lkHeapLeOn_back_of_le hwf hle) (heapClosed_old_of_le hnd0 hle) hl0 hci

theorem liveLevelsIn_back_of_dfsAlloc {H0 H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (hwf : LkHeapWf H) (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H)
    (halloc : LkDfsExprAlloc H0 H) (hus : LiveLevelsIn H p us) : LiveLevelsIn H0 p us := by
  cases us with
  | nil => exact hus
  | cons _ _ =>
    rcases hus with ⟨_, _, hc, _, _⟩
    have hl0 : LkLiveObjAtH H0 p := liveObjAtH0_of_ctor_not_dfsTag halloc hc fun o hok ⟨ht, _⟩ => by
      rcases hok with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        (simp [h] at ht)
    exact liveLevelsIn_mono_on (lkHeapLeOn_back_of_le hwf hle) (heapClosed_old_of_le hnd0 hle) hl0
      ⟨_, _, hc, ‹_›, ‹_›⟩

end

/-! ## 2. Subheap-Tracking Exact-RC `lk_dec` (`lkAlgRc_dec_pin_sub`) & `MultiHeap` Realloc -/

private theorem lkInDeg_congr_r {H1 H2 : LkHeapMap} :
    ∀ (addrs : List (BitVec 64)) (q : BitVec 64),
      (∀ p ∈ addrs, ∀ o1, H1 p = some o1 → ∃ o2, H2 p = some o2 ∧ o2.pay = o1.pay) →
      (∀ p ∈ addrs, H1 p = none → H2 p = none) → lkInDeg H1 addrs q = lkInDeg H2 addrs q
  | [], _, _, _ => rfl
  | p :: ps, q, hs, hn => by
    dsimp only [lkInDeg]
    rw [lkInDeg_congr_r ps q (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hn x (List.mem_cons_of_mem _ hx))]
    cases h1 : H1 p with
    | none => rw [hn p List.mem_cons_self h1]
    | some o1 => obtain ⟨o2, h2, hp⟩ := hs p List.mem_cons_self o1 h1; rw [h2]; dsimp only; rw [hp]

private theorem lkInDeg_erase_eq_r {H : LkHeapMap} {o : BitVec 64} {eo : LkHeapObj}
    (ho : H o = some eo) (p : BitVec 64) :
    ∀ {addrs : List (BitVec 64)}, addrs.Nodup → o ∈ addrs →
      lkInDeg H addrs p = eo.pay.children.count p + lkInDeg (H.erase o) (addrs.erase o) p
  | [], _, hm => by cases hm
  | a :: tl, hnd, hm => by
    rw [List.nodup_cons] at hnd
    by_cases ha : a = o
    · subst ha; simp only [List.erase_cons_head, lkInDeg, ho]
      congr 1; refine lkInDeg_congr_r tl p ?_ ?_
      · intro q hq o1 h1
        have hne : q ≠ a := fun h => hnd.1 (h ▸ hq)
        exact ⟨o1, by simp [LkHeapMap.erase, hne, h1], rfl⟩
      · intro q hq h1
        have hne : q ≠ a := fun h => hnd.1 (h ▸ hq)
        simp [LkHeapMap.erase, hne, h1]
    · have htl : o ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
      have hneB : (a == o) = false := beq_false_of_ne ha
      have her : (a :: tl).erase o = a :: tl.erase o := List.erase_cons_tail (by simp [hneB])
      rw [her]; simp only [lkInDeg, show (H.erase o) a = H a by simp [LkHeapMap.erase, ha]]
      rw [lkInDeg_erase_eq_r ho p hnd.2 htl]; omega

private theorem lkInDeg_ge_of_pin_r {H0 H : LkHeapMap} {addrs0 addrs : List (BitVec 64)}
    (hnd0 : addrs0.Nodup) (hnd : addrs.Nodup)
    (hdom0 : ∀ p, (∃ o, H0 p = some o) ↔ p ∈ addrs0)
    (hdom : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) (hle : H0 ⊆_heap H) (q : BitVec 64) :
    lkInDeg H0 addrs0 q ≤ lkInDeg H addrs q := by
  have hsub : ∀ xs addrs1 : List (BitVec 64), xs.Nodup → addrs1.Nodup →
      (∀ x ∈ xs, x ∈ addrs1) →
      (∀ x ∈ xs, ∀ o0, H0 x = some o0 → ∃ o, H x = some o ∧ o.pay = o0.pay) →
      lkInDeg H0 xs q ≤ lkInDeg H addrs1 q := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _; exact Nat.zero_le _
    | cons a tl ih =>
      intro addrs1 hndX hnd1 hmem hpay; rw [List.nodup_cons] at hndX
      have haIn : a ∈ addrs1 := hmem a List.mem_cons_self
      have hsplit : ∀ (ys : List (BitVec 64)), ys.Nodup → a ∈ ys →
          lkInDeg H ys q =
            (match H a with | some o => o.pay.children.count q | none => 0) +
            lkInDeg H (ys.erase a) q := by
        intro ys; induction ys with
        | nil => intro _ h; cases h
        | cons y yr ihy =>
          intro hndY hmY; rw [List.nodup_cons] at hndY
          by_cases hya : y = a
          · subst hya; simp only [List.erase_cons_head, lkInDeg]; rfl
          · have hmYr : a ∈ yr := (List.mem_cons.mp hmY).resolve_left (Ne.symm hya)
            have hneB : (y == a) = false := beq_false_of_ne hya
            have her : (y :: yr).erase a = y :: yr.erase a := List.erase_cons_tail (by simp [hneB])
            rw [her]; simp only [lkInDeg]; rw [ihy hndY.2 hmYr]; omega
      rw [hsplit addrs1 hnd1 haIn]; simp only [lkInDeg]
      have htlLe := ih (addrs1.erase a) hndX.2 (List.Nodup.erase a hnd1)
        (fun x hx => (List.mem_erase_of_ne fun (h : x = a) => hndX.1 (h ▸ hx)).mpr
          (hmem x (List.mem_cons_of_mem _ hx)))
        (fun x hx => hpay x (List.mem_cons_of_mem _ hx))
      cases h0a : H0 a with
      | none => simp only; omega
      | some oa =>
        obtain ⟨oa', hoa', hpEq⟩ := hpay a List.mem_cons_self oa h0a
        rw [hoa']; simp only [hpEq]; omega
  exact hsub addrs0 addrs hnd0 hnd
    (fun x hx => let ⟨o0, ho0⟩ := (hdom0 x).mpr hx; let ⟨o, ho, _⟩ := hle x o0 trivial ho0
      (hdom x).mp ⟨o, ho⟩)
    (fun x _ o0 ho0 => let ⟨o, ho, hp, _⟩ := hle x o0 trivial ho0; ⟨o, ho, hp⟩)

private theorem lkHeapPin_erase_none_r {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {addrs : List (BitVec 64)} {o : BitVec 64} {eo : LkHeapObj}
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hacc : LkRcAcc H addrs R)
    (heo : H o = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hRgt : R_pin0 o < R o) : H0 o = none := by
  cases h0 : H0 o with
  | none => rfl
  | some o0 =>
    exfalso; obtain ⟨addrs0, hacc0, hpos0⟩ := hPinBase
    rcases hpos0 o o0 h0 with hsk0 | hgt0
    · have hsk := hPin.2 o o0 eo h0 heo hsk0; rw [hsk] at hlast
      simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
    · have hindLe := lkInDeg_ge_of_pin_r hacc0.1 hacc.1 hacc0.2.1 hacc.2.1 hPin.1 o
      rcases hacc.2.2 o eo heo with hsk | ⟨hb, _, hub⟩
      · rw [hsk] at hlast; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
      · unfold lkRcIsLastRef lkRcLastMt at hlast
        simp only [Bool.or_eq_true, beq_iff_eq] at hlast
        rcases hlast with h1 | hmt
        · rw [h1] at hb; simp at hb; omega
        · rw [hmt] at hub; simp at hub

private theorem lkHeapPin_erase_of_none_r {H0 H : LkHeapMap} {o : BitVec 64}
    (hPin : LkHeapPin H0 H) (hnone : H0 o = none) : LkHeapPin H0 (H.erase o) := by
  refine ⟨fun p o0 _ h0 => ?_, fun p o0 o' h0 ho' hs => ?_⟩
  · have hne : p ≠ o := fun h => by subst h; rw [hnone] at h0; cases h0
    obtain ⟨o', ho', hr⟩ := hPin.1 p o0 trivial h0
    exact ⟨o', by simp [LkHeapMap.erase, hne, ho'], hr⟩
  · have hne : p ≠ o := fun h => by subst h; rw [hnone] at h0; cases h0
    simp only [LkHeapMap.erase, hne, ↓reduceIte] at ho'; exact hPin.2 p o0 o' h0 ho' hs

private def lkQChildCnt_r (Hq : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | q :: qs, p =>
    (match Hq q with | some oq => oq.pay.children.count p | none => 0) + lkQChildCnt_r Hq qs p

private theorem lkQChildCnt_append_r (Hq : LkHeapMap) (a b : List (BitVec 64)) (p : BitVec 64) :
    lkQChildCnt_r Hq (a ++ b) p = lkQChildCnt_r Hq a p + lkQChildCnt_r Hq b p := by
  induction a with | nil => simp [lkQChildCnt_r] | cons _ _ ih => simp [lkQChildCnt_r, ih]; omega

private theorem lkQChildCnt_congr_r {Hq1 Hq2 : LkHeapMap} :
    ∀ (qs : List (BitVec 64)) (p : BitVec 64), (∀ q ∈ qs, Hq1 q = Hq2 q) →
      lkQChildCnt_r Hq1 qs p = lkQChildCnt_r Hq2 qs p
  | [], _, _ => rfl
  | q :: qs, p, h => by
    simp only [lkQChildCnt_r, h q List.mem_cons_self]
    rw [lkQChildCnt_congr_r qs p fun x hx => h x (List.mem_cons_of_mem _ hx)]

private def PinSubDropInv_r (H0 Horig : LkHeapMap) (R : BitVec 64 → Nat) (H Hq : LkHeapMap)
    (addrs Q cs : List (BitVec 64)) : Prop :=
  LkHeapPin H0 H ∧ LkHeapSubEq H Horig ∧ Q.Nodup ∧ (∀ q, (∃ o, Hq q = some o) ↔ q ∈ Q) ∧
  (∀ p, H p = none ∨ Hq p = none) ∧
  LkRcAcc H addrs (fun p => R p + cs.count p + lkQChildCnt_r Hq Q p)

private theorem lkHeapSubEq_erase_r {H Horig : LkHeapMap} {c : BitVec 64}
    (h : LkHeapSubEq H Horig) : LkHeapSubEq (H.erase c) Horig := fun p o' hp => by
  by_cases hpc : p = c
  · subst hpc; simp [LkHeapMap.erase] at hp
  · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact h p o' hp

private theorem lkHeapSubEq_freeze_r {H Horig : LkHeapMap} {c : BitVec 64} {ec : LkHeapObj}
    (h : LkHeapSubEq H Horig) (hHc : H c = some ec) :
    LkHeapSubEq (H.insert c { ec with hdr := { ec.hdr with rc := lkRcStuckSt } }) Horig := by
  intro p o' hp; by_cases hpc : p = c
  · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
    exact h p ec hHc
  · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact h p o' hp

private theorem pinSubDropInv_child_r {H0 Horig : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {c : BitVec 64} {cs : List (BitVec 64)} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hinv : PinSubDropInv_r H0 Horig R H Hq addrs Q (c :: cs))
    (hstep : LkDecChildOomPost H Hq LkPersistMap.empty Q c P) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c fun H1 Q1 Hq1 =>
      P H1 Q1 Hq1 ∧ ∃ addrs1, PinSubDropInv_r H0 Horig R H1 Hq1 addrs1 Q1 cs := by
  obtain ⟨hPin, hSub, hqnd, hdomQ, hdisj, hacc⟩ := hinv
  unfold LkDecChildOomPost at hstep ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hsc] at hstep ⊢
    refine ⟨hstep, addrs, hPin, hSub, hqnd, hdomQ, hdisj, hacc.1, hacc.2.1, fun p o ho => ?_⟩
    rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
    · exact Or.inl hsk
    · right
      have hcntLe : cs.count p ≤ (c :: cs).count p := by rw [List.count_cons]; omega
      exact ⟨by dsimp only at hb ⊢; omega, hpos, hub⟩
  · rw [ite_eq_right hsc] at hstep ⊢; simp only [LkPersistMap.empty] at hstep ⊢
    cases hHc : H c with
    | none => rw [hHc] at hstep; exact False.elim hstep
    | some ec =>
      rw [hHc] at hstep; dsimp only at hstep ⊢
      by_cases hlast : lkRcIsLastRef ec.hdr.rc = true
      · rw [ite_eq_left hlast] at hstep ⊢; obtain ⟨hp1, hp2⟩ := hstep
        have hcNone0 : H0 c = none := lkHeapPin_erase_none_r hPinBase hPin hacc hHc hlast
          (by have := hRge c; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega)
        constructor
        · refine ⟨hp1, addrs.erase c, lkHeapPin_erase_of_none_r hPin hcNone0,
            lkHeapSubEq_erase_r hSub, List.nodup_append.mpr
              ⟨hqnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
              fun x hx y hy hxy => by
                rw [List.mem_singleton] at hy; subst hy; subst hxy
                obtain ⟨oq, hoq⟩ := (hdomQ x).mpr hx
                exact (hdisj x).elim (fun hn => by rw [hHc] at hn; cases hn)
                  (fun hn => by rw [hoq] at hn; cases hn)⟩, ?_, ?_, ?_⟩
          · intro q; by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqc, hdomQ q]
          · intro p; by_cases hpc : p = c
            · subst hpc; exact Or.inl (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc, ↓reduceIte]; exact hdisj p
          · have hcMem : c ∈ addrs := (hacc.2.1 c).mp ⟨ec, hHc⟩
            have hcNotQ : c ∉ Q := fun hm =>
              let ⟨oq, hoq⟩ := (hdomQ c).mpr hm
              (hdisj c).elim (fun hn => by rw [hHc] at hn; cases hn)
                (fun hn => by rw [hoq] at hn; cases hn)
            refine ⟨List.Nodup.erase c hacc.1, fun p => ?_, fun p o ho => ?_⟩
            · by_cases hpc : p = c
              · subst hpc; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                  fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
              · simp only [LkHeapMap.erase, hpc, ↓reduceIte, List.mem_erase_of_ne hpc]
                exact hacc.2.1 p
            · have hpc : p ≠ c := fun h => by subst h; simp [LkHeapMap.erase] at ho
              simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
              have hindEq := lkInDeg_erase_eq_r hHc p hacc.1 hcMem
              have hqEq : lkQChildCnt_r (Hq.insert c ec) (Q ++ [c]) p =
                  lkQChildCnt_r Hq Q p + ec.pay.children.count p := by
                rw [lkQChildCnt_append_r]
                have h1 := lkQChildCnt_congr_r (Hq1 := Hq.insert c ec) (Hq2 := Hq) Q p
                  fun q hq => by simp [LkHeapMap.insert, show q ≠ c from fun h => hcNotQ (h ▸ hq)]
                rw [h1]; dsimp only [lkQChildCnt_r]; simp [LkHeapMap.insert]
              rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
              · exact Or.inl hsk
              · right; dsimp only at hb ⊢; rw [hqEq]
                have hcntC : (c :: cs).count p = cs.count p := by
                  rw [List.count_cons, beq_false_of_ne (Ne.symm hpc)]; simp
                rw [hcntC] at hb; omega
        · let ecF : LkHeapObj := { ec with hdr := { ec.hdr with rc := lkRcStuckSt } }
          let H1 : LkHeapMap := H.insert c ecF
          have hdomF : ∀ p, (∃ x, H1 p = some x) ↔ (∃ x, H p = some x) := fun p => by
            by_cases hpc : p = c
            · subst hpc; simp [H1, LkHeapMap.insert, hHc]
            · simp [H1, LkHeapMap.insert, hpc]
          have hdegF : ∀ p, lkInDeg H1 addrs p = lkInDeg H addrs p := fun p =>
            lkInDeg_congr_r addrs p
              (fun q _ o1 h1 => by
                by_cases hqc : q = c
                · subst hqc; simp only [H1, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                  subst h1; exact ⟨ec, hHc, rfl⟩
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩)
              (fun q _ h1 => by
                by_cases hqc : q = c
                · subst hqc; simp [H1, LkHeapMap.insert] at h1
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact h1)
          refine ⟨hp2, addrs, ⟨fun p o0 _ h0 => ?_, fun p o0 o' h0 ho' hs => ?_⟩,
            lkHeapSubEq_freeze_r hSub hHc, hqnd, hdomQ,
            fun p => (hdisj p).imp (fun hn => by
              cases h1 : H1 p with
              | none => exact h1
              | some x => obtain ⟨y, hy⟩ := (hdomF p).mp ⟨x, h1⟩; rw [hn] at hy; cases hy) id,
            ⟨hacc.1, fun p => (hdomF p).trans (hacc.2.1 p), fun p o ho => ?_⟩⟩
          · obtain ⟨o, ho, hr⟩ := hPin.1 p o0 trivial h0
            by_cases hpc : p = c
            · subst hpc; have heq : ec = o := Option.some.inj (hHc.symm.trans ho)
              subst heq; exact ⟨ecF, by simp [LkHeapMap.insert]; rfl, hr⟩
            · exact ⟨o, by simp [LkHeapMap.insert, hpc, ho], hr⟩
          · by_cases hpc : p = c
            · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'
              subst ho'; rfl
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho'; exact hPin.2 p o0 o' h0 ho' hs
          · by_cases hpc : p = c
            · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
              subst ho; exact Or.inl rfl
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho; rw [hdegF p]
              have hcntC : (c :: cs).count p = cs.count p := by
                rw [List.count_cons, beq_false_of_ne (Ne.symm hpc)]; simp
              rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
              · exact Or.inl hsk
              · right; dsimp only at hb ⊢; rw [hcntC] at hb; exact ⟨hb, hpos, hub⟩
      · have hnf : lkRcIsLastRef ec.hdr.rc = false := Bool.eq_false_iff.mpr hlast
        rw [ite_eq_right hlast] at hstep ⊢
        have hdecAcc := lkRcAcc_dec_shared
          (R := fun p => R p + cs.count p + lkQChildCnt_r Hq Q p)
          (by have hEq : rcAdd1 (fun p => R p + cs.count p + lkQChildCnt_r Hq Q p) c =
                  (fun p => R p + (c :: cs).count p + lkQChildCnt_r Hq Q p) := by
                funext p; unfold rcAdd1; rw [List.count_cons]; by_cases hpc : p = c
                · subst hpc; simp; omega
                · rw [beq_false_of_ne (Ne.symm hpc), ite_eq_right hpc]; simp
              rwa [hEq]) hHc hnf
        refine ⟨hstep, addrs, lkHeapPin_decSharedAt c hPin,
          lkHeapSubEq_trans (lkHeapSubEq_decSharedAt H c) hSub, hqnd, hdomQ, fun p =>
          (hdisj p).imp (fun hn => by
            cases hd : (H.decSharedAt c) p with
            | none => rfl
            | some x => obtain ⟨y, hy⟩ := (hacc.2.1 p).mpr ((hdecAcc.2.1 p).mp ⟨x, hd⟩)
                        rw [hn] at hy; cases hy) id, hdecAcc⟩

private theorem pinSubDropInv_children_r {H0 Horig : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q) :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      PinSubDropInv_r H0 Horig R H Hq addrs Q cs →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs fun H1 Q1 Hq1 =>
        P H1 Q1 Hq1 ∧ ∃ addrs1, PinSubDropInv_r H0 Horig R H1 Hq1 addrs1 Q1 []
  | [], _, _, addrs, _, _, hinv, hstep => ⟨hstep, addrs, hinv⟩
  | _ :: _, _, _, _, _, _, hinv, hstep =>
    lkDecChildOomPost_mono (pinSubDropInv_child_r hPinBase hRge hinv hstep) fun _ _ _ ⟨hp, _, hi⟩ =>
      pinSubDropInv_children_r hPinBase hRge hi hp

private theorem lkWorklistDropOomSafe_conj_pinSub_r {H0 Horig : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {PostH : LkHeapMap → Prop}
    (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q) :
    ∀ {k : Nat} {cur : BitVec 64} {oc : LkHeapObj} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)},
      PinSubDropInv_r H0 Horig R H Hq addrs Q oc.pay.children →
      LkWorklistDropOomSafe LkPersistMap.empty PostH k cur oc H Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty
        (fun H' => PostH H' ∧ LkHeapPin H0 H' ∧ LkHeapSubEq H' Horig) k cur oc H Q Hq
  | 0, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (pinSubDropInv_children_r hPinBase hRge hinv hdrop)
      fun _ _ _ ⟨⟨hq, hhq, hP⟩, _, hinv1⟩ => ⟨hq, hhq, hP, hinv1.1, hinv1.2.1⟩
  | _ + 1, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (pinSubDropInv_children_r hPinBase hRge hinv hdrop)
      fun H1 Q1 Hq1 ⟨hbr, addrs1, hinv1⟩ => by
      rcases hbr with ⟨hq, hhq, hP⟩ | ⟨Q1', nxt, onxt, hQ1eq, hqnxt, hnext⟩
      · exact Or.inl ⟨hq, hhq, hP, hinv1.1, hinv1.2.1⟩
      · refine Or.inr ⟨Q1', nxt, onxt, hQ1eq, hqnxt, ?_⟩
        obtain ⟨hPin1, hSub1, hqnd1, hdomQ1, hdisj1, hacc1⟩ := hinv1
        subst hQ1eq
        have hqndSplit : Q1'.Nodup ∧ nxt ∉ Q1' := by
          rw [List.nodup_append] at hqnd1
          exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
        have hqPopEq : ∀ p, lkQChildCnt_r Hq1 (Q1' ++ [nxt]) p =
            onxt.pay.children.count p + lkQChildCnt_r (Hq1.erase nxt) Q1' p := fun p => by
          rw [lkQChildCnt_append_r]
          have h1 := lkQChildCnt_congr_r (Hq1 := Hq1) (Hq2 := Hq1.erase nxt) Q1' p fun q hq => by
            simp [LkHeapMap.erase, show q ≠ nxt from fun h => hqndSplit.2 (h ▸ hq)]
          rw [h1]; dsimp only [lkQChildCnt_r]; rw [hqnxt]; dsimp only; omega
        have hinvNext : PinSubDropInv_r H0 Horig R H1 (Hq1.erase nxt) addrs1 Q1'
            onxt.pay.children := by
          refine ⟨hPin1, hSub1, hqndSplit.1, fun q => ?_, fun p => ?_,
            ⟨hacc1.1, hacc1.2.1, fun p o ho => ?_⟩⟩
          · by_cases hqn : q = nxt
            · subst hqn; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                fun hm => absurd hm hqndSplit.2⟩
            · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
              have h0 := hdomQ1 q
              simp only [List.mem_append, List.mem_singleton, hqn, or_false] at h0; exact h0
          · by_cases hpn : p = nxt
            · subst hpn; exact Or.inr (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hdisj1 p
          · rcases hacc1.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
            · exact Or.inl hsk
            · right; simp only [List.count_nil, Nat.add_zero] at hb; rw [hqPopEq p] at hb
              dsimp only at hb ⊢; omega
        exact lkWorklistDropOomSafe_conj_pinSub_r hPinBase hRge hinvNext hnext

public section

/-- Pinned subheap-tracking exact-RC `lk_dec` (`lkAlgRc_dec_pin_sub`): identical to
`lkAlgRc_dec_pin`, ALSO returning `LkHeapSubEq H' H` (so `LkDfsExprAlloc H0 H` is preserved across
every OOM / pointer-sharing `lk_dec`!). -/
theorem lkAlgRc_dec_pin_sub {M : Nat} {rt o : BitVec 64} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapSubEq H' H →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' → LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, hrc, hRlive⟩
  have hR0live : ∀ p, rcSupp R p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R o p hp)
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnf : LkDecNonFreeAt H o := hskip.elim Or.inl (Or.inr ∘ Or.inl)
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwf 0#64 eo ho).1 rfl)
        · rw [(hwf o eo ho).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hFr hm hnf fun m' hm' => ?_
    rw [hEq] at hm'
    exact hQ 0#32 H m' hPin (lkHeapSubEq_refl H) (LkHeapLeOn.refl _ H)
      ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, lkRcInv_weaken_R (rc_le_add1 R o) hrc, hR0live⟩ hm'
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop0 := lkRcAcc_drop_oom_safe hwf hnd hacc heo hlast
      have hoNone0 : H0 o = none := lkHeapPin_erase_none_r hPinBase hPin hacc heo hlast
        (by have := hRge o; dsimp only [rcAdd1]; rw [ite_eq_left rfl]; omega)
      have hoMem : o ∈ addrs := (hacc.2.1 o).mp ⟨eo, heo⟩
      have hpinInv0 : PinSubDropInv_r H0 H R (H.erase o) LkHeapMap.empty (addrs.erase o) []
          eo.pay.children := by
        refine ⟨lkHeapPin_erase_of_none_r hPin hoNone0,
          lkHeapSubEq_erase_r (lkHeapSubEq_refl H), List.nodup_nil,
          fun q => ⟨(fun ⟨_, h⟩ => by cases h), (fun hm => by cases hm)⟩, fun _ => Or.inr rfl,
          ⟨List.Nodup.erase o hacc.1, fun p => ?_, fun p op hp => ?_⟩⟩
        · by_cases hpo : p = o
          · subst hpo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
          · simp only [LkHeapMap.erase, hpo, ↓reduceIte, List.mem_erase_of_ne hpo]; exact hacc.2.1 p
        · have hpo : p ≠ o := fun h => by subst h; simp [LkHeapMap.erase] at hp
          simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
          have hindEq := lkInDeg_erase_eq_r heo p hacc.1 hoMem
          rcases hacc.2.2 p op hp with hsk | ⟨hb, hpos, hub⟩
          · exact Or.inl hsk
          · right; unfold rcAdd1 at hb; rw [ite_eq_right hpo, Nat.add_zero] at hb
            dsimp only [lkQChildCnt_r]; omega
      have hdrop := lkWorklistDropOomSafe_conj_pinSub_r hPinBase hRge hpinInv0 hdrop0
      refine lkTwoZoneExt_dec_free_step hFr hm heo hlast hdrop
        fun H' m' ⟨hPost, hPin', hSub'⟩ hm' => ?_
      obtain ⟨hwf', hnd', hrc', hsubFull, hleR⟩ := hPost
      have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp =>
        (hR0live p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleR p oq (TwoZoneReach.root hp) hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have htc' : LkHeapTcWf M H' :=
        ⟨fun p o' a s d ls c hp' hpay =>
            let ⟨o0, ho0, hpe, _⟩ := hsubFull p o' hp'; htc.1 p o0 a s d ls c ho0 (hpe ▸ hpay),
         hnd', fun p e he => htc.2.2 p e (liveExprIn_mono (lkHeapSubEq_to_le hSub') he)⟩
      have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsubFull p o' hp'; hmpz p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzB' : LkHeapMpzBoundWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsubFull p o' hp'; hmpzB p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hcs' : ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' objs sc hpay => by
        obtain ⟨o0, ho0, hpe, _, _, hcse, hcape⟩ := hsubFull p o' hp'
        rw [hcse, hcape]; exact hcs p o0 ho0 objs sc (hpe ▸ hpay)
      exact hQ 1#32 H' m' hPin' hSub' hleR
        ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩ hm'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hsubD := lkHeapSubEq_decSharedAt H o
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      refine lkTwoZoneExt_dec_nonfree_step hFr hm (Or.inr (Or.inr ⟨eo, heo, hnf⟩)) fun m' hm' => ?_
      exact hQ 0#32 (H.decSharedAt o) m' (lkHeapPin_decSharedAt o hPin) hsubD hle.to_on
        ⟨fun p o' hp' => let ⟨o0, ho0, _⟩ := hsubD p o' hp'; hwf p o0 ho0,
         fun p o' hp' c hc => let ⟨o0, ho0, hpy, _⟩ := hsubD p o' hp'
           hup c (hnd p o0 ho0 c (hpy ▸ hc)),
         lkHeapTcWf_decSharedAt htc o,
         fun p o' a s d ls c hp' hpy => let ⟨o0, ho0, hpe, _⟩ := hsubD p o' hp'
           hmpz p o0 a s d ls c ho0 (hpe ▸ hpy),
         fun p o' a s d ls c hp' hpy => let ⟨o0, ho0, hpe, _⟩ := hsubD p o' hp'
           hmpzB p o0 a s d ls c ho0 (hpe ▸ hpy),
         lkObjCsSzWf_decSharedAt hcs o,
         ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩, fun q hq => hup q (hR0live q hq)⟩ hm'

/-- `LkTwoZoneExtInv`-aware wrapper around `c0MheapReallocSpec` deriving `16 ≤ oldCap` directly
from `MultiHeapInv` and exposing `newCap ≤ max oldCap (allocCap newSz.toNat)`! -/
theorem lkTwoZoneExt_realloc_buf_max {rt p newSz : BitVec 64} {oldCap : Nat} {bs : List UInt8}
    {H : LkHeapMap} {extRest : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hp0 : p ≠ 0#64) (hnsz0 : newSz ≠ 0#64)
    (hbsLen : bs.length = oldCap) (hextNone : extRest p = none)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
      bytes p bs ⋆ F) m)
    (hQ : ∀ np m',
      ((np = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
          bytes p bs ⋆ F) m') ∨
       (∃ newCap bs', np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ newSz.toNat ≤ newCap ∧
         newCap ≤ max oldCap (allocCap newSz.toNat) ∧ 16 ≤ newCap ∧ newCap % 16 = 0 ∧
         np.toNat + newCap < 2 ^ 64 ∧ extRest np = none ∧ bs'.length = newCap ∧
         bs'.take (min oldCap newSz.toNat) = bs.take (min oldCap newSz.toNat) ∧
         (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest np newCap) ⋆
           bytes np bs' ⋆ F) m')) →
      Q (np, ()) m') :
    c0MheapReallocSpec (rt, p, newSz, ()) m Q X := by
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hp0]
  rcases sep_pure_l.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
      (bytes p bs ⋆ F)) m) with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest p oldCap) 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ bytes p bs ⋆ F)) m)
  have hliveP : w.live p = some oldCap := w.extra p oldCap (AllocMap.insert_self _ _ _)
  have hcapPos : 0 < oldCap := by
    have hM : (MultiHeapInv rt w.regs w.live ⋆
        (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         LkPersistMem LkPersistMap.empty ⋆ bytes p bs ⋆ F)) m := by
      dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW
    obtain ⟨mMH, mOth, huM, hdM, hmh, _⟩ := sep_iff.mp hM
    rcases hmh with ⟨st, _, hregsEq, hml, hmSt⟩
    have hreg : ∀ regs0, (regionsMem regs0 ⋆ (fun _ => True)) mMH →
        multiLive regs0 p = some oldCap → 16 ≤ oldCap := by
      intro regs0; induction regs0 with
      | nil => intro _ h; simp [multiLive, AllocMap.empty] at h
      | cons r rs ih =>
        intro hrm hml'; dsimp only [multiLive] at hml'
        cases hrp : r.live p with
        | some c =>
          rw [hrp] at hml'; injection hml' with hEq; subst hEq
          have hA : (AllocHeapInv r.h r.base r.cap r.live ⋆
              (regionsMem rs ⋆ fun _ => True)) mMH := by dsimp only [regionsMem] at hrm; fperm hrm
          obtain ⟨m1, _, _, _, hAh, _⟩ := sep_iff.mp hA
          rcases hAh with ⟨s, hsWf, hliveS, _⟩
          rw [← hliveS] at hrp; unfold HeapState.liveAt at hrp
          split at hrp
          · dsimp only at hrp
            cases hpg : s.pages[(p.toNat - s.dataBase.toNat) >>> pageShift]? with
            | none => rw [hpg] at hrp; cases hrp
            | some pm =>
              rw [hpg] at hrp; dsimp only at hrp
              by_cases hlg : pm.state = pageLarge ∧ ((p.toNat - s.dataBase.toNat) &&& pageMask) = 0
              · rw [ite_eq_left hlg] at hrp; injection hrp with hEq; subst hEq
                have hiLt : (p.toNat - s.dataBase.toNat) >>> pageShift < s.pages.length := by
                  cases hlt : decide ((p.toNat - s.dataBase.toNat) >>> pageShift < s.pages.length)
                  · rw [List.getElem?_eq_none (by simp at hlt; omega)] at hpg; cases hpg
                  · simp at hlt; exact hlt
                have hgetD :
                    s.pages.getD ((p.toNat - s.dataBase.toNat) >>> pageShift) default = pm := by
                  rw [List.getD_eq_getElem?_getD, hpg]; rfl
                obtain ⟨ord, _, hrun, _⟩ := hsWf.2.2 _ hiLt (hgetD ▸ hlg.1)
                rw [hgetD] at hrun
                have hpos1 : 1 ≤ pm.run_pages.toNat := by
                  rw [hrun, Nat.shiftLeft_eq, Nat.one_mul]
                  exact Nat.one_le_pow ord 2 (by decide)
                rw [show pageSize = 4096 from rfl]
                exact Nat.le_trans (by decide : 16 ≤ 1 * 4096) (Nat.mul_le_mul_right 4096 hpos1)
              · rw [ite_eq_right hlg] at hrp
                by_cases hsl : pm.state = pageSlab
                · rw [ite_eq_left hsl] at hrp; split at hrp
                  · injection hrp with hEq; subst hEq
                    have h16 : ∀ sc : Nat, 16 ≤ slabStride sc := fun sc => by
                      match sc with
                      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
                      | 16 | 17 | 18 | 19 | 20 | 21 | 22 => decide
                      | n + 23 => exact Nat.le_refl 16
                    exact h16 _
                  · cases hrp
                · rw [ite_eq_right hsl] at hrp; cases hrp
          · cases hrp
        | none =>
          rw [hrp] at hml'
          have hA : (regionsMem rs ⋆ fun _ => True) mMH := by
            dsimp only [regionsMem] at hrm
            obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp
              (by fperm hrm : (regionsMem rs ⋆ (AllocHeapInv r.h r.base r.cap r.live ⋆
                fun _ => True)) mMH)
            exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
          exact ih hA hml'
    have hrm0 : (regionsMem st.regs ⋆ fun _ => True) mMH := by
      unfold mheapMem at hmSt
      obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp (by fperm hmSt : (regionsMem st.regs ⋆ _) mMH)
      exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
    have h16 := hreg st.regs hrm0 (by rw [hregsEq, hml]; exact hliveP)
    omega
  have hregP : (region p oldCap ⋆ (w.mem ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m :=
    sep_mono (P' := region p oldCap) (fun _ hb => hbsLen ▸ bytes_to_region hb)
      (by fperm hmW : (bytes p bs ⋆ (w.mem ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hOldDisj := lkZoneCore_disjoint_of_region (p := p) (cap := oldCap)
    (F := LkPersistMem LkPersistMap.empty ⋆ F) w hcapPos (by fperm hregP)
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F, oldCap, bs, hliveP, hbsLen,
    by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW, ?_⟩
  rw [ite_eq_right hnsz0]
  intro np m' hres
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', newCap, bs', hgeom, hnp0, hnpAl, hnszLe, hmaxCap, h16, hcapAl, hfit, hnpNone, hbs'Len,
      htake, hm'⟩
  · have hcore := lkZoneCore_pack (m := m') w
      (F := LkPersistMem LkPersistMap.empty ⋆ bytes p bs ⋆ F)
      (by dsimp only [LkZoneCoreData.mem]; fperm hm')
    exact hQ 0#64 m' (Or.inl ⟨rfl, by
      have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest p oldCap) 0 ⋆
          LkPersistMem LkPersistMap.empty) ⋆ (bytes p bs ⋆ F)) m' := by fperm hcore
      have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
          (bytes p bs ⋆ F)) m' := sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
      fperm h1⟩)
  · have hnpExtNone : extRest np = none := by
      cases hx : extRest np with
      | none => rfl
      | some c =>
        have hne : np ≠ p := fun h => by subst h; rw [hextNone] at hx; cases hx
        have hlive : w.live np = some c :=
          w.extra np c (by rw [AllocMap.insert_ne _ hne]; exact hx)
        rw [AllocMap.erase_ne _ hne, hlive] at hnpNone; cases hnpNone
    have hNewDisj : np ∉ w.addrs ∧ (0 < w.rm.delCap → np ≠ w.rm.delStack) ∧
        ∀ q o lc, H q = some o → o.pay.mpzBuf? = some (np, lc) → False := by
      refine ⟨fun h => ?_, fun hpos heq => ?_, fun q o lc hq hmb => ?_⟩
      · have hne : np ≠ p := fun heq => hOldDisj.1 (heq ▸ h)
        obtain ⟨o, ho⟩ := (w.domH np).mpr h
        rw [AllocMap.erase_ne _ hne, (w.objWf np o (Or.inl ho)).2.2.2.2.1] at hnpNone
        cases hnpNone
      · subst heq
        have hne : w.rm.delStack ≠ p := Ne.symm (hOldDisj.2.2.1 hpos)
        rw [AllocMap.erase_ne _ hne, (w.capPos hpos).2.1] at hnpNone; cases hnpNone
      · have hne : np ≠ p := fun heq => hOldDisj.2.2.2 q o lc (Or.inl hq) (heq ▸ hmb)
        rw [AllocMap.erase_ne _ hne, ((w.objWf q o (Or.inl hq)).2.2.2.2.2.2 np lc hmb).2.2]
          at hnpNone
        cases hnpNone
    let liveNew := AllocMap.insert (AllocMap.erase w.live p) np newCap
    have hliveNew_of_old : ∀ q c, q ≠ np → q ≠ p → w.live q = some c → liveNew q = some c :=
      fun q c h1 h2 hwq => by
        dsimp only [liveNew]; rw [AllocMap.insert_ne _ h1, AllocMap.erase_ne _ h2]; exact hwq
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest np newCap) 0 :=
      { w with
        regs := regs', live := liveNew,
        capPos := fun hpos =>
          let ⟨a, b, c, d, e⟩ := w.capPos hpos
          ⟨a, hliveNew_of_old _ _ (Ne.symm (hNewDisj.2.1 hpos)) (Ne.symm (hOldDisj.2.2.1 hpos)) b,
            c, d, e⟩,
        extra := fun q c hqc => by
          by_cases hqn : q = np
          · subst hqn; rw [AllocMap.insert_self] at hqc; cases hqc
            exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqn] at hqc
            have hqp : q ≠ p := fun heq => by subst heq; rw [hextNone] at hqc; cases hqc
            exact hliveNew_of_old q c hqn hqp
              (w.extra q c (by rw [AllocMap.insert_ne _ hqp]; exact hqc)),
        objWf := fun q o hqo => by
          have hw := w.objWf q o hqo
          rcases hqo with hqH | hqQ
          · have hqMem := (w.domH q).mp ⟨o, hqH⟩
            refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
              hliveNew_of_old q o.cap (fun h => hNewDisj.1 (h ▸ hqMem))
                (fun h => hOldDisj.1 (h ▸ hqMem)) hw.2.2.2.2.1, hw.2.2.2.2.2.1, fun d l hdl => ?_⟩
            have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
            exact ⟨a, b, hliveNew_of_old d l (fun h => hNewDisj.2.2 q o l hqH (h ▸ hdl))
              (fun h => hOldDisj.2.2.2 q o l (Or.inl hqH) (h ▸ hdl)) hl⟩
          · exact False.elim (by cases hqQ)
        liveDom := fun q => by
          by_cases hqn : q = np
          · subst hqn; simp [liveNew, AllocMap.insert_self]
          · by_cases hqp : q = p
            · subst hqp; simp only [liveNew, AllocMap.insert_ne _ hqn, AllocMap.erase_self,
                hextNone, reduceCtorEq, exists_false, List.not_mem_nil, false_or, false_iff,
                not_or, not_and, not_exists]
              exact ⟨hOldDisj.1, hOldDisj.2.2.1,
                fun r o lc hro hmb => hOldDisj.2.2.2 r o lc hro hmb⟩
            · simp only [liveNew, AllocMap.insert_ne _ hqn, AllocMap.erase_ne _ hqp]
              rw [w.liveDom q]
              simp only [AllocMap.insert_ne _ hqp] }
    have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ bytes np bs' ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w', liveNew]; fperm hm')
    exact hQ np m' (Or.inr ⟨newCap, bs', hnp0, hnpAl, hnszLe, hmaxCap, h16, hcapAl, hfit,
      hnpExtNone,
      hbs'Len, htake, by
        have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest np newCap) 0 ⋆
            LkPersistMem LkPersistMap.empty) ⋆ (bytes np bs' ⋆ F)) m' := by fperm hcore
        have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest np newCap) ⋆
            (bytes np bs' ⋆ F)) m' := sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
        fperm h1⟩)

/-! ## 3. Exact-RC Stealing Constructor & `apply_rev_args` Wrappers -/

private theorem ctor_obj_wf_cs_r {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (ht : tag ≤ lkMaxCtorTag) (ho : objs.length = nObj)
    (hon : nObj ≤ lkMaxCtorNumObjs) (hs : sc.length = nSc) (hSc8 : nSc % 8 = 0)
    (hcsLt : 8 + nObj * 8 + nSc < 65536) (hge : 8 + nObj * 8 + nSc ≤ cap) (hle : cap ≤ 2 ^ 64) :
    (LkObjPayload.ctor objs sc).Wf (lkMkCtorHdr tag nObj nSc) cap ∧
    LkObjCsSzWf ⟨lkMkCtorHdr tag nObj nSc, cap, .ctor objs sc⟩ ∧
    (lkMkCtorHdr tag nObj nSc).rc = 1#32 ∧ (lkMkCtorHdr tag nObj nSc).rc ≠ 0#32 ∧
    (lkMkCtorHdr tag nObj nSc).tag.toNat = tag ∧ (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
  have ht256 : tag < 256 := Nat.lt_of_le_of_lt ht (by decide)
  have ho256 : nObj < 256 := Nat.lt_of_le_of_lt hon (by decide)
  have hal : lkCtorAlignedSize nObj nSc = 8 + nObj * 8 + nSc := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have h1 : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht256]
  have h2 : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho256]
  have h3 : (lkMkCtorHdr tag nObj nSc).csSz.toNat = 8 + nObj * 8 + nSc := by
    simp only [lkMkCtorHdr, hal, ite_eq_left hcsLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsLt]
  refine ⟨⟨h1.symm ▸ ht, h2.trans ho.symm, ho.symm ▸ hon, by rw [ho, hs]; exact hge, hle⟩,
    fun _ _ hp => by
      cases hp; exact ⟨by rw [ho, hs, h3]; exact Nat.le_refl _, by rw [h3]; exact hge⟩,
    rfl, by simp [lkMkCtorHdr], h1, h2⟩

private theorem pay_ctor1_r (p c0 : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0] []).atPtr p cap =
      (cell64 (p + 8#64) c0 ⋆ region (p + 16#64) (cap - 16)) := by
  funext m; simp only [LkObjPayload.atPtr, array64, bytes_nil, List.length_cons, List.length_nil,
    sep_emp]

private theorem pay_ctor1_u64_r (p c0 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0] (scalarToBytes i64 d)).atPtr p cap =
      (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  funext m
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hlen, sep_emp]
  change (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) m = _
  rfl

private theorem pay_ctor2_r (p c0 c1 : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1] []).atPtr p cap =
      (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ region (p + 24#64) (cap - 24)) := by
  funext m; simp only [LkObjPayload.atPtr, array64, bytes_nil, List.length_cons, List.length_nil,
    sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]

private theorem pay_ctor2_u64_r (p c0 c1 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1] (scalarToBytes i64 d)).atPtr p cap =
      (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) d ⋆
       region (p + 32#64) (cap - 32)) := by
  funext m
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hlen, sep_emp,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
  change (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) d ⋆
    region (p + 32#64) (cap - 32)) m = _
  rfl

/-- Exact-RC `lk_expr_mk_bvar` returning BOTH `LkHeapPin H H'` AND `LkDfsExprAlloc H H'`! -/
theorem lkAlgRc_expr_mk_bvar_alloc {M : Nat} {rt idx : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt : LkAlgRcState M H R) (hn : LiveNatIn H idx n) (hsc : isTaggedScalar idx = true)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H H' → LkDfsExprAlloc H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') :
    lkExprMkBVarExtSpec (rt, idx, ()) m Q X := by
  have hnsF : isTaggedScalar idx = false → False := fun h => by rw [hsc] at h; cases h
  dsimp only [lkExprMkBVarExtSpec]; rw [ite_eq_right hnsF]
  have hunbN : (lkUnbox idx).toNat = n := by
    rcases hn with (⟨hsm, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
    · unfold lkMaxSmallNat at hsm; unfold lkUnbox lkBox
      have h1 : ((BitVec.ofNat 64 n <<< 1) ||| 1#64) = BitVec.ofNat 64 (2 * n + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; cases k with
        | zero =>
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
          simp [show (2 * n + 1) % 2 = 1 by omega]
        | succ j =>
          have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
            (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false) ⟨j, by omega⟩
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            hj, Bool.or_false, hk, show j < 64 by omega, show ¬(j + 1 < 1) by omega,
            show j + 1 - 1 = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
          rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
      rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    · rw [(hSt.1 idx o ho).2] at hsc; cases hsc
    · cases hp
  by_cases hge : lkExprMaxBvr ≤ (lkUnbox idx).toNat
  · rw [ite_eq_left hge]
    exact hQ 0#64 H m (lkHeapPin_refl H) (lkDfsExprAlloc_refl H)
      (by rw [ite_eq_left rfl]; exact hSt) hm fun h => absurd rfl h
  · rw [ite_eq_right hge]
    have hlt : n < lkExprMaxBvr := by omega
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    · exact hQ 0#64 H m' (lkHeapPin_refl H) (lkDfsExprAlloc_refl H)
        (by rw [ite_eq_left rfl]; exact hSt)
        (hKeep regs m' ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1) fun h => absurd rfl h
    · have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 0 1 8, cap := cap,
          pay := .ctor [idx] (scalarToBytes i64 (LkExpr.bvar n).data) }
      obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
        ctor_obj_wf_cs_r (tag := 0) (nObj := 1) (nSc := 8) (cap := cap) (objs := [idx])
          (sc := scalarToBytes i64 (LkExpr.bvar n).data)
          (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide)
          h24 hcapLt
      have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [pay_ctor1_u64_r, ← hunbN]; fperm hm1
      obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
        hnone heoWf rfl hm1Pay
      have hSt1 : LkAlgRcState M H (rcAddList R [idx]) := by
        refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1,
          lkRcInv_add_scalar hSt.1 (Or.inr hsc) hSt.2.2.2.2.2.2.1, fun q hq => ?_⟩
        by_cases hqi : q = idx
        · subst hqi; exact Or.inr (Or.inl hsc)
        · exact hSt.2.2.2.2.2.2.2 q (by
            dsimp only [rcSupp]
            simp only [rcSupp, rcAddList, rcAdd1, hqi, ↓reduceIte] at hq
            omega)
      have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
      have hbvar : LiveExprIn (H.insert p eo) p (.bvar n) :=
        ⟨idx, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveNatIn_mono hle0 hn, hlt⟩
      have ⟨_, hSt'⟩ := lkAlgRc_insert_fresh_steal hSt1 hp0 hpNs hfresh heoRc1 rfl
        (fun _ _ _ _ _ h => by cases h) heoCs
        (fun c hc => by simp at hc; subst hc; exact Or.inr (Or.inl hsc))
        fun e he => by
          have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
            by_cases hqp : q = p
            · subst hqp; exact ⟨hp0, hpNs⟩
            · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
          have heq := liveExprIn_func hwf' he hbvar; subst heq; exact ⟨Nat.zero_le _, trivial⟩
      have hTagOk : LkDfsExprTagOk eo := Or.inl ⟨rfl, rfl, idx, (LkExpr.bvar n).data, rfl⟩
      exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh (lkHeapPin_refl H) hfresh)
        (lkDfsExprAlloc_insert_fresh (lkDfsExprAlloc_refl H) hTagOk)
        (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => hbvar

private theorem liveNatIn_liveObjAt_r {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) : LkLiveObjAtH H p := by
  rcases hn with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
  · exact Or.inr (Or.inl (isTaggedScalar_lkBox _))
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hp

private theorem liveLitIn_liveObjAt_r {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (hl : LiveLitIn H p l) : LkLiveObjAtH H p := by
  cases l <;> (rcases hl with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
               · exact Or.inr (Or.inr ⟨o, ho⟩)
               · cases hp)

private theorem liveNameIn_liveObjAt_r {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hn : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [hn]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases hn with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveLevelIn_liveObjAt_r {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [hu]; exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveLevelsIn_liveObjAt_r {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (hus : LiveLevelsIn H p us) : LkLiveObjAtH H p := by
  cases us with
  | nil => rw [hus]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases hus with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem lkNatHash_small_r {n : Nat} (hle : n ≤ lkMaxSmallNat) :
    lkNatHash n = BitVec.ofNat 64 n := by
  unfold lkNatHash lkHashLimbs
  by_cases hn0 : n = 0
  · subst hn0; simp [lkNatLimbs, lkTrimZeroLimbs]
  · have hdiv : n / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)
    have hlimbs : lkNatLimbs n = [BitVec.ofNat 64 n] := by
      rw [lkNatLimbs, dite_eq_right (fun h => absurd h hn0), hdiv, lkNatLimbs, dite_eq_left rfl]
    have hne : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)] at ht
      exact hn0 ht
    rw [hlimbs]; simp [lkTrimZeroLimbs, hne, lkHashLimbsAcc]

private theorem liveLitIn_to_litHashAt_r {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {l : LkLiteral} {m : Mem 64} (hwfH : LkHeapWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hinv : LkLiveHeapInv rt H m) (hl : LiveLitIn H p l) : lkLitHashAt p l.hash m := by
  cases l with
  | natVal n =>
    rcases hl with ⟨vp, hc, hv⟩
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_nil, sep_emp] at hm
    have htag0 : hdr.tag = 0#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hc.2.1, hdr, vp, _, by fperm hm, ?_⟩
    rw [ite_eq_left htag0]
    change lkNatHashAt vp (lkNatHash n) m
    rcases hv with (⟨hle, rfl⟩ | ⟨_, eV, maV, msV, mdV, lsV, lcV, hoV, _, hpayV, hmdV, hmsV,
        hposV, htopV, hvalV⟩) | ⟨_, _, _, _, hp, _⟩
    · unfold lkNatHashAt; rw [ite_eq_left (isTaggedScalar_lkBox _)]
      have hsm : (BitVec.ofNat 64 n).toNat ≤ lkMaxSmallNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]; exact hle
      rw [lkBox_unbox_small _ hsm, lkNatHash_small_r hle]
    · unfold lkNatHashAt; rw [ite_eq_right (by simp [(hwfH vp eV hoV).2])]
      obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv hoV
      unfold LkHeapObj.atPtr at hobj; rw [hpayV] at hobj
      unfold LkObjPayload.atPtr at hobj; simp only [hmdV, ↓reduceIte] at hobj
      have hleMax := hmpzB vp eV maV msV mdV lsV lcV hoV hpayV
      have hlt31 : lsV.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hleMax; omega
      have hsle : msV.sle 0#32 = false := by
        unfold BitVec.sle
        rw [BitVec.toInt_eq_toNat_cond (n := 32) msV, show (0#32 : BitVec 32).toInt = 0 by decide]
        simp only [show 2 * msV.toNat < 2 ^ 32 by omega, ↓reduceIte]
        exact decide_eq_false (by omega)
      exact ⟨msV, mdV, lsV, _, by
        rw [ite_eq_right (by simp [hsle])]
        exact ⟨hmsV, hlt31, by fperm hobj,
          by rw [← hvalV, lkNatHash, UnivTcCicEnvWpFreshRc.lkNatLimbs_limbsVal hposV htopV]⟩⟩
    · cases hp
  | strVal bs =>
    rcases hl with ⟨sp, hc, hs⟩
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_nil, sep_emp] at hm
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hc.2.1, hdr, sp, _, by fperm hm, ?_⟩
    rw [ite_eq_right (by rw [htag1]; decide)]
    exact ⟨bs, liveStrIn_to_lkStringMemAt hinv hs, rfl⟩

private theorem bytes_sc64_r (p v : BitVec 64) : bytes p (scalarToBytes i64 v) = cell64 p v := rfl

private theorem liveNameIn_to_nameHashAt_r {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {nm : LkName} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H p nm) :
    lkNameHashAt p nm.hash m := by
  cases nm with
  | anonymous => rw [hnm]; unfold lkNameHashAt; rw [ite_eq_left (by decide)]; rfl
  | str pre bs =>
    rcases hnm with ⟨a, b, hc, _, _⟩
    obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil, sep_emp,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [a, b].length = 2 from rfl,
      show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 from rfl,
      bytes_sc64_r] at hm
    unfold lkNameHashAt; rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨_, by fperm hm⟩
  | num pre k =>
    rcases hnm with ⟨a, b, hc, _, _⟩
    obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil, sep_emp,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [a, b].length = 2 from rfl,
      show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 from rfl,
      bytes_sc64_r] at hm
    unfold lkNameHashAt; rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨_, by fperm hm⟩

private theorem liveLevelIn_to_levelDataAt_r {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {u : LkLevel} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hu : LiveLevelIn H p u) :
    lkLevelDataAt p u.data m := by
  cases u with
  | zero => rw [hu]; unfold lkLevelDataAt; rw [ite_eq_left (by decide)]; rfl
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨a, hc, _⟩
    obtain ⟨hdr, F, _, hoth, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_nil, sep_emp, show [a].length = 1 from rfl,
      show bytes (p + BitVec.ofNat 64 (8 + 1 * 8)) (scalarToBytes i64 _) =
        cell64 (p + 16#64) _ from rfl] at hm
    have hoth1 : hdr.other = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
    have hoff : p + 8#64 + (1#8 : BitVec 8).setWidth 64 <<< 3 = p + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    unfold lkLevelDataAt; rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨hdr, _, by rw [hoth1, hoff]; fperm hm⟩
  | max _ _ | imax _ _ =>
    rcases hu with ⟨a, b, hc, _, _⟩
    obtain ⟨hdr, F, _, hoth, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil, sep_emp, show [a, b].length = 2 from rfl,
      show bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 _) =
        cell64 (p + 24#64) _ from rfl] at hm
    have hoth2 : hdr.other = 2#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
    have hoff : p + 8#64 + (2#8 : BitVec 8).setWidth 64 <<< 3 = p + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    unfold lkLevelDataAt; rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨hdr, _, by rw [hoth2, hoff]; fperm hm⟩

private theorem liveLevelsIn_to_listMemAt_r {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {us : List LkLevel} {p : BitVec 64}, LiveLevelsIn H p us →
      lkLevelListMemAt p (us.map LkLevel.data) m
  | [], _, h => by rw [h]; change isTaggedScalar 1#64 = true; decide
  | _ :: _, _, ⟨hd, tl, hc, hhd, htl⟩ => by
    obtain ⟨_, _, _, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil, sep_emp,
      show _ + 8#64 + 8 = _ + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
    exact ⟨hc.2.1, hd, tl, _, by fperm hm, liveLevelIn_to_levelDataAt_r hinv hhd,
      liveLevelsIn_to_listMemAt_r hinv htl⟩

private theorem lkExprSortData_eq_r (u : LkLevel) :
    lkExprSortData u.data = (LkExpr.sort u).data := by
  unfold lkExprSortData LkExpr.data lkExprMkData lkExprFlagsWord
  cases lkLvlDataHasMVar u.data <;> cases lkLvlDataHasParam u.data <;> rfl

private theorem lkHeapLe_trans_reach_r {H H1 H2 : LkHeapMap} {R : BitVec 64 → Nat}
    (hnd : LkHeapNoDanglingH H) (hRlive : ∀ x, rcSupp R x → LkLiveObjAtH H x)
    (h01 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2) :
    LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := by
  have hfp := liveFootprint_reach hnd hRlive
  exact h01.trans (h12.anti fun q hq =>
    heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ h01 (fun _ x => TwoZoneReach.root x) q hq)

private theorem liveExprIn_no_emptySc_r {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {objs : List (BitVec 64)} (hpay : eo.pay = .ctor objs []) {e : LkExpr}
    (he : LiveExprIn (H.insert p eo) p e) : False := by
  have hBad : ∀ {t os sc}, sc.length ≥ 8 →
      LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc → False := by
    intro t os sc hsl hc
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hp', _⟩⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
      rw [hpay] at hp; injection hp with _ hsc; rw [← hsc] at hsl; simp at hsl
    · cases hp'
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact hBad (by simp [scalarToBytes_length]; decide) hc
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact hBad (by simp [scalarToBytes_length]; decide) hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hBad (by simp [scalarToBytes_length]; decide) hc
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hBad (by simp [scalarToBytes_length]; decide) hc

/-- Exact-RC `lk_lit_mk_nat` on `LkTwoZoneExtInv` + `LkAlgRcState` (stealing `val`!). -/
theorem lkAlgRc_lit_mk_nat {M : Nat} {rt val : BitVec 64} {n : Nat} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R val)) (hn : LiveNatIn H val n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLitIn H' r (.natVal n)) → Q (r, ()) m') :
    lkLitMkExtSpec 0 (rt, val, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgRc_dec_pin hFr hPinBase hPin hRge hSt hm1Ext fun _ H' m' hPin' hle' hSt' hm' =>
      hQ 0#64 H' m' hPin' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h16, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap, pay := .ctor [val] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_r (tag := 0) (nObj := 1) (nSc := 0) (cap := cap) (objs := [val]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) (by decide) h16 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_r]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hlit : LiveLitIn (H.insert p eo) p (.natVal n) :=
      ⟨val, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNatIn_mono hle0 hn⟩
    have ⟨_, hSt'⟩ := lkAlgRc_insert_fresh_steal (cs := [val]) hSt hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact liveNatIn_liveObjAt_r hn)
      fun e he => False.elim (liveExprIn_no_emptySc_r (eo := eo) rfl he)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hlit⟩

/-- Exact-RC `lk_expr_mk_lit` on `LkTwoZoneExtInv` + `LkAlgRcState` (stealing `lit`!). -/
theorem lkAlgRc_expr_mk_lit {M : Nat} {rt lit : BitVec 64} {l : LkLiteral} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R lit)) (hl : LiveLitIn H lit l)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lit l)) → Q (r, ()) m') :
    lkExprMkLitExtSpec (rt, lit, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hAt : lkLitHashAt lit l.hash m := liveLitIn_to_litHashAt_r hSt.1 hSt.2.2.2.2.1 hinv hl
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, R0, hAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgRc_dec_pin hFr hPinBase hPin hRge hSt hm1Ext fun _ H' m' hPin' hle' hSt' hm' =>
      hQ 0#64 H' m' hPin' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap,
        pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit l).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_r (tag := 9) (nObj := 1) (nSc := 8) (cap := cap) (objs := [lit])
        (sc := scalarToBytes i64 (LkExpr.lit l).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_u64_r, ← lkExprLitData_eq_data l]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hexpr : LiveExprIn (H.insert p eo) p (.lit l) :=
      ⟨lit, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLitIn_mono hle0 hl⟩
    have ⟨_, hSt'⟩ := lkAlgRc_insert_fresh_steal (cs := [lit]) hSt hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact liveLitIn_liveObjAt_r hl)
      fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p
          · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hexpr; subst heq; exact ⟨Nat.zero_le _, trivial⟩
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hexpr⟩

/-- Exact-RC `lk_expr_mk_const` on `LkTwoZoneExtInv` + `LkAlgRcState` (stealing `[nm, us]`!). -/
theorem lkAlgRc_expr_mk_const {M : Nat} {rt nm us : BitVec 64} {nmN : LkName} {lvls : List LkLevel}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nm) us))
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us lvls)
    (hdb : ∀ u ∈ lvls, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.const nmN lvls)) → Q (r, ()) m') :
    lkExprMkConstExtSpec (rt, nm, us, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hNAt : lkNameHashAt nm nmN.hash m := liveNameIn_to_nameHashAt_r hinv hnm
  have hUAt : lkLevelListMemAt us (lvls.map LkLevel.data) m := liveLevelsIn_to_listMemAt_r hinv hus
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨nmN.hash, lvls.map LkLevel.data, regs, live, rm, R0, hNAt, hUAt, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hcomm : rcAdd1 (rcAdd1 R nm) us = rcAdd1 (rcAdd1 R us) nm := by
      funext q; dsimp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin hFr hPinBase hPin (fun q => by
        have := hRge q; dsimp only [rcAdd1]; omega) (hcomm ▸ hSt) hm1Ext
      fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    exact lkAlgRc_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 =>
      hQ 0#64 H2 m3 hPin2
        (lkHeapLe_trans_reach_r hSt.2.1
          (fun x hx => hSt.2.2.2.2.2.2.2 x (by dsimp only [rcSupp, rcAdd1] at hx ⊢; omega))
          (hle1.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, rcAdd1] at hq ⊢; omega))
          hle2)
        (by rw [ite_eq_left rfl]; exact hSt2) hm3 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 4 2 8, cap := cap,
        pay := .ctor [nm, us] (scalarToBytes i64 (LkExpr.const nmN lvls).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_r (tag := 4) (nObj := 2) (nSc := 8) (cap := cap) (objs := [nm, us])
        (sc := scalarToBytes i64 (LkExpr.const nmN lvls).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h32 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_u64_r, ← lkExprConstData_eq_data nmN lvls]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hexpr : LiveExprIn (H.insert p eo) p (.const nmN lvls) :=
      ⟨nm, us, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle0 hnm, liveLevelsIn_mono hle0 hus, hdb⟩
    have hRcList : rcAdd1 (rcAdd1 R nm) us = rcAddList R [nm, us] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have ⟨_, hSt'⟩ := lkAlgRc_insert_fresh_steal (cs := [nm, us]) (hRcList ▸ hSt) hp0 hpNs hfresh
      heoRc1 rfl (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact liveNameIn_liveObjAt_r hnm
        · exact liveLevelsIn_liveObjAt_r hus)
      fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p
          · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hexpr; subst heq; exact ⟨Nat.zero_le _, trivial⟩
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hexpr⟩

/-- Exact-RC `lk_level_mk_succ` on `LkTwoZoneExtInv` + `LkAlgRcState` (stealing `u`!). -/
theorem lkAlgRc_level_mk_succ {M : Nat} {rt u : BitVec 64} {uE : LkLevel} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R u)) (hu : LiveLevelIn H u uE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE)) → Q (r, ()) m') :
    lkLevelMkSuccExtSpec (rt, u, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hAt : lkLevelDataAt u uE.data m := liveLevelIn_to_levelDataAt_r hinv hu
  refine ⟨uE.data, hAt, ?_⟩
  by_cases hgt : lkLevelMaxDepth < lkLvlDataDepth uE.data + 1
  · rw [ite_eq_left hgt]
    exact lkAlgRc_dec_pin hFr hPinBase hPin hRge hSt hm fun _ H' m' hPin' hle' hSt' hm' =>
      hQ 0#64 H' m' hPin' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rw [ite_eq_right hgt]
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
      exact lkAlgRc_dec_pin hFr hPinBase hPin hRge hSt hm1Ext fun _ H' m' hPin' hle' hSt' hm' =>
        hQ 0#64 H' m' hPin' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      have hdataEq : lkLevelSuccData uE.data = (LkLevel.succ uE).data := rfl
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (LkLevel.succ uE).data) }
      obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
        ctor_obj_wf_cs_r (tag := 1) (nObj := 1) (nSc := 8) (cap := cap) (objs := [u])
          (sc := scalarToBytes i64 (LkLevel.succ uE).data)
          (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide)
          h24 hcapLt
      have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [pay_ctor1_u64_r, ← hdataEq]; fperm hm1
      obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
        hnone heoWf rfl hm1Pay
      have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
      have hlv : LiveLevelIn (H.insert p eo) p (.succ uE) :=
        ⟨u, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveLevelIn_mono hle0 hu⟩
      have ⟨_, hSt'⟩ := lkAlgRc_insert_fresh_steal (cs := [u]) hSt hp0 hpNs hfresh heoRc1 rfl
        (fun _ _ _ _ _ h => by cases h) heoCs
        (fun c hc => by simp at hc; subst hc; exact liveLevelIn_liveObjAt_r hu)
        fun e he => by
          cases e with
          | fvar _ => exact ⟨Nat.zero_le _, trivial⟩
          | bvar _ | mvar _ | sort _ | lit _ =>
            rcases he with ⟨_, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp', _⟩⟩, _⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              rw [heoTag] at ht; cases ht
            · cases hp'
          | const _ _ | app _ _ | mdata _ _ =>
            rcases he with ⟨_, _, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp', _⟩⟩, _⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              rw [heoTag] at ht; cases ht
            · cases hp'
          | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
            rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp', _⟩⟩, _⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              rw [heoTag] at ht; cases ht
            · cases hp'
          | letE _ _ _ _ _ =>
            rcases he with ⟨_, _, _, _, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp', _⟩⟩, _⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              rw [heoTag] at ht; cases ht
            · cases hp'
      exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle0.to_on
        (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hlv⟩

/-- Exact-RC `lk_expr_mk_sort` on `LkTwoZoneExtInv` + `LkAlgRcState` (stealing `u`!). -/
theorem lkAlgRc_expr_mk_sort {M : Nat} {rt u : BitVec 64} {uE : LkLevel} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R u)) (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    lkExprMkSortExtSpec (rt, u, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hAt : lkLevelDataAt u uE.data m := liveLevelIn_to_levelDataAt_r hinv hu
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨uE.data, regs, live, rm, R0, hAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgRc_dec_pin hFr hPinBase hPin hRge hSt hm1Ext fun _ H' m' hPin' hle' hSt' hm' =>
      hQ 0#64 H' m' hPin' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (LkExpr.sort uE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_r (tag := 3) (nObj := 1) (nSc := 8) (cap := cap) (objs := [u])
        (sc := scalarToBytes i64 (LkExpr.sort uE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_u64_r, ← lkExprSortData_eq_r uE]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hexpr : LiveExprIn (H.insert p eo) p (.sort uE) :=
      ⟨u, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle0 hu, hdb⟩
    have ⟨_, hSt'⟩ := lkAlgRc_insert_fresh_steal (cs := [u]) hSt hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact liveLevelIn_liveObjAt_r hu)
      fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p
          · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hexpr; subst heq; exact ⟨Nat.zero_le _, trivial⟩
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hexpr⟩

/-- Exact-RC `lk_list_cons` on `LkTwoZoneExtInv` + `LkAlgRcState` (stealing `[hd, tl]`!). -/
theorem lkAlgRc_list_cons {M : Nat} {rt hd tl : BitVec 64} {u : LkLevel} {us : List LkLevel}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R hd) tl))
    (hu : LiveLevelIn H hd u) (hus : LiveLevelsIn H tl us)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelsIn H' r (u :: us)) → Q (r, ()) m') :
    lkListConsExtSpec (rt, hd, tl, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hcomm : rcAdd1 (rcAdd1 R hd) tl = rcAdd1 (rcAdd1 R tl) hd := by
      funext q; dsimp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; dsimp only [rcAdd1]; omega)
      (hcomm ▸ hSt) hm1Ext fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    exact lkAlgRc_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 =>
      hQ 0#64 H2 m3 hPin2
        (lkHeapLe_trans_reach_r hSt.2.1
          (fun x hx => hSt.2.2.2.2.2.2.2 x (by dsimp only [rcSupp, rcAdd1] at hx ⊢; omega))
          (hle1.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, rcAdd1] at hq ⊢; omega))
          hle2)
        (by rw [ite_eq_left rfl]; exact hSt2) hm3 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 1 2 0, cap := cap, pay := .ctor [hd, tl] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_r (tag := 1) (nObj := 2) (nSc := 0) (cap := cap) (objs := [hd, tl]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_r]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hcons : LiveLevelsIn (H.insert p eo) p (u :: us) :=
      ⟨hd, tl, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle0 hu, liveLevelsIn_mono hle0 hus⟩
    have hRcList : rcAdd1 (rcAdd1 R hd) tl = rcAddList R [hd, tl] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have ⟨_, hSt'⟩ := lkAlgRc_insert_fresh_steal (cs := [hd, tl]) (hRcList ▸ hSt) hp0 hpNs hfresh
      heoRc1 rfl (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact liveLevelIn_liveObjAt_r hu
        · exact liveLevelsIn_liveObjAt_r hus)
      fun e he => False.elim (liveExprIn_no_emptySc_r (eo := eo) rfl he)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hcons⟩

/-- Exact-RC `lk_apply_rev_args` on `LkTwoZoneExtInv` + `LkAlgRcState` (consuming `fnOwned`!). -/
theorem lkAlgRc_apply_rev_args {M : Nat} {rt fnOwned revArgs cnt : BitVec 64} {fnE : LkExpr}
    {revPtrs : List (BitVec 64)} {argEs : List LkExpr} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext (array64 revArgs revPtrs ⋆ F))
    (hSt : LkAlgRcState M H (rcAdd1 R fnOwned)) (hfn : LiveExprIn H fnOwned fnE)
    (hrlen : revPtrs.length = argEs.length) (hcntLe : cnt.toNat ≤ argEs.length)
    (hcnt61 : cnt.toNat < 2 ^ 61) (_hfit : 8 * revPtrs.length < 2 ^ 64)
    (hargs : ∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i])
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 revArgs revPtrs ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 revArgs revPtrs ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') :
    lkApplyRevArgsLiveSpec lkExprMkAppExtSpec (rt, fnOwned, revArgs, cnt, ()) m Q X := by
  refine ⟨hcnt61, ?_⟩
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ argEs.length) (cur : BitVec 64) (curE : LkExpr)
      (H1 : LkHeapMap) (m1 : Mem 64),
      LkAlgRcState M H1 (rcAdd1 R cur) → LiveExprIn H1 cur curE →
      (∀ (i : Nat) (hi : i < argEs.length),
        LiveExprIn H1 (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ array64 revArgs revPtrs ⋆ F) m1 →
      (∀ r H2 m2, LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 →
        LkAlgRcState M H2 (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ array64 revArgs revPtrs ⋆ F) m2 →
        (r ≠ 0#64 → H1 ⊆_heap H2 ∧
          LiveExprIn H2 r (lkMkAppSpine curE (argEs.drop (argEs.length - rem)))) →
        Q (r, ()) m2) →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec rt revArgs rem cur Q m1 := by
    intro rem; induction rem with
    | zero =>
      intro _ cur curE H1 m1 hSt1 hcur _ hm1 hQ1
      have hcurNe := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hcur).1
      have hdrop : argEs.drop (argEs.length - 0) = [] := by simp
      exact hQ1 cur H1 m1 (LkHeapLeOn.refl _ H1) (by rw [ite_eq_right hcurNe]; exact hSt1) hm1
        fun _ => ⟨LkHeapLe.refl H1, by rw [hdrop]; exact hcur⟩
    | succ k ih =>
      intro hkLe cur curE H1 m1 hSt1 hcur hargs1 hm1 hQ1
      have hkLt : k < revPtrs.length := by omega
      have hmul : BitVec.ofNat 64 (k * 8) = BitVec.ofNat 64 (8 * k) := by rw [Nat.mul_comm]
      have hcell : (cell64 (revArgs + BitVec.ofNat 64 (k * 8)) (revPtrs[k]'hkLt) ⋆
          (array64 revArgs (revPtrs.take k) ⋆
           array64 (revArgs + BitVec.ofNat 64 (8 * (k + 1))) (revPtrs.drop (k + 1)) ⋆
           LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F)) m1 := by
        rw [hmul]
        have hsp := array64_focus revArgs revPtrs hkLt
        have hm1' : (array64 revArgs revPtrs ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F)) m1 := by fperm hm1
        have hadd : revArgs + BitVec.ofNat 64 (8 * k) + 8 =
            revArgs + BitVec.ofNat 64 (8 * (k + 1)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hsp, hadd] at hm1'; fperm hm1'
      have hidx : argEs.length - 1 - (argEs.length - (k + 1)) = k := by omega
      have hargLive :
          LiveExprIn H1 (revPtrs[k]'hkLt) (argEs[argEs.length - (k + 1)]'(by omega)) := by
        have h := hargs1 (argEs.length - (k + 1)) (by omega)
        simpa only [hidx] using h
      refine ⟨revPtrs[k]'hkLt, _, hcell, ?_⟩
      refine lkAlgRc_inc hSt1 (liveExprIn_liveObjAtH hargLive) (by fperm hm1)
        fun m2 hleInc hSt2 hm2 => ?_
      have hPinBase := lkPinBase_empty
      refine lkAlgRc_expr_mk_app hFr hPinBase (lkHeapPin_empty _) (fun _ => Nat.zero_le _) hSt2
        (liveExprIn_mono hleInc hcur) (liveExprIn_mono hleInc hargLive) hm2
        fun nxt H3 m3 _ hleApp hSt3 hm3 hres => ?_
      have hle13 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H3 :=
        lkHeapLe_trans_reach_r hSt1.2.1
          (fun x hx => hSt1.2.2.2.2.2.2.2 x (by dsimp only [rcSupp, rcAdd1] at hx ⊢; omega))
          (hleInc.to_on.anti fun _ _ => trivial) hleApp
      by_cases hn0 : nxt = 0#64
      · dsimp only; rw [ite_eq_left hn0] at hSt3 ⊢
        exact hQ1 0#64 H3 m3 hle13 (by rw [ite_eq_left rfl]; exact hSt3) (by fperm hm3)
          fun h => absurd rfl h
      · dsimp only; rw [ite_eq_right hn0] at hSt3 ⊢
        obtain ⟨hle23, hnxtLive⟩ := hres hn0
        have hleAll13 : H1 ⊆_heap H3 := hleInc.trans hle23
        have hdropStep : argEs.drop (argEs.length - (k + 1)) =
            argEs[argEs.length - (k + 1)]'(by omega) :: argEs.drop (argEs.length - k) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          congr 1; congr 1; omega
        refine ih (by omega) nxt (.app curE (argEs[argEs.length - (k + 1)]'(by omega))) H3 m3
          hSt3 hnxtLive (fun i hi => liveExprIn_mono hleAll13 (hargs1 i hi)) (by fperm hm3)
          fun r H4 m4 hle34 hSt4 hm4 hres4 => ?_
        have hle14 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H4 :=
          lkHeapLe_trans_reach_r hSt1.2.1
            (fun x hx => hSt1.2.2.2.2.2.2.2 x (by dsimp only [rcSupp, rcAdd1] at hx ⊢; omega))
            hle13 hle34
        exact hQ1 r H4 m4 hle14 hSt4 hm4 fun hr0 =>
          let ⟨hle34All, hlive4⟩ := hres4 hr0
          ⟨hleAll13.trans hle34All, by
            rw [hdropStep]; simpa [lkMkAppSpine] using hlive4⟩
  exact hloop cnt.toNat hcntLe fnOwned fnE H m hSt hfn hargs hm hQ

end


/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkHeapSubEq
#assert_std3 lkHeapSubEq_refl
#assert_std3 lkHeapSubEq_trans
#assert_std3 lkHeapSubEq_to_le
#assert_std3 lkHeapSubEq_incAtN
#assert_std3 lkHeapSubEq_decSharedAt
#assert_std3 LkDfsExprTagOk
#assert_std3 LkDfsExprAlloc
#assert_std3 lkDfsExprAlloc_refl
#assert_std3 lkDfsExprAlloc_trans
#assert_std3 lkDfsExprAlloc_of_sub
#assert_std3 lkDfsExprAlloc_incAtN
#assert_std3 lkDfsExprAlloc_decSharedAt
#assert_std3 lkDfsExprAlloc_insert_fresh
#assert_std3 lkHeapLeOn_back_of_le
#assert_std3 heapClosed_old_of_le
#assert_std3 liveExprIn_fvar_back_of_dfsAlloc
#assert_std3 lkHeapFVarsFreshForGen_of_dfsAlloc
#assert_std3 liveVLCtxChainWfCastB_back_of_dfsAlloc
#assert_std3 liveLevelIn_back_of_dfsAlloc
#assert_std3 liveCInfoIn_back_of_dfsAlloc
#assert_std3 liveLevelsIn_back_of_dfsAlloc
#assert_std3 lkAlgRc_dec_pin_sub
#assert_std3 lkTwoZoneExt_realloc_buf_max
#assert_std3 lkAlgRc_expr_mk_bvar_alloc
#assert_std3 lkAlgRc_lit_mk_nat
#assert_std3 lkAlgRc_expr_mk_lit
#assert_std3 lkAlgRc_expr_mk_const
#assert_std3 lkAlgRc_level_mk_succ
#assert_std3 lkAlgRc_expr_mk_sort
#assert_std3 lkAlgRc_list_cons
#assert_std3 lkAlgRc_apply_rev_args

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
