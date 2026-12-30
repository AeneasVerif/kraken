/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyLevel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictExprBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Polymorphic `instantiate_lparams`: 4-Word DFS Core, Cache, Cleanup & Descent
(`SingleFile/UnivV2Tc4Part2PolyExprBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) shard 1/2 for real compiled
`lk_expr_instantiate_lparams.body` on exact-RC `LkTwoZoneExtInv` + `LkHeapPin` (`0` `LkBaseWorld`):

1. **Public Spec (`lkExprInstantiateLParamsPinLeSpec`)**:
   - Accepts purely borrowed `LiveExprIn H ep e`, `LiveLpsIn H psp lps`, `LiveLevelsIn H vsp lvs`
     with `∀ v ∈ lvs, v.DepthBounded`, `LkExprNatsBound e`, `∀ nm ∈ lps, LkNameNatsBound nm`, and
     `∀ v ∈ lvs, LkLevelNatsBound v` (`e.BVarRangeBounded` and `lkMDataDepth ≤ M` are derived
     automatically from `LiveExprIn` + `LkAlgHeapInvLe`!), returning `LkHeapPin H H'`, exact
     `if r = 0#64 then R else rcAdd1 R r`, and `v2ExprInstRel lps lvs e rE`.
2. **4-Word DFS Stack & Exact-RC Accounting (`LkLInstFrameP`, `linstTotalRcP`,
`LkLInstLoopInvLe`)**:
   - Exact RC sum `R q + lkRepSlotRc cb.slots q + linstStackRcP frames q + res_rc`, 4-word stack
     load/store/push/pop helpers, `cacheBaseExtD` + `LkExtFramed` lemmas, and live-expr tag/field
     accessors.
3. **OOM Cleanup / Teardown & Full Descent WP (`lk_linst_after_loop_pin_le_wp`,
   `lk_linst_descent_pin_le_wp`)**:
   - Zero-leak OOM unwind (`lk_dec` slots 2/3) + `c0_mheap_free(stk)` + `lk_rep_cache_destroy` +
     `c0_mheap_free(craw)`,
   - Full descent: `!hasLevelParam` short-circuit, `lk_is_likely_unshared` + `lk_rep_cache_lookup`,
     `.sort` (`lk_level_instantiate` + `lk_expr_mk_sort` + cache insert), `.const`
     (`lk_level_list_instantiate` + `lk_expr_mk_const` + cache insert), and compound 4-word push
     with `c0_mheap_realloc` growth.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyExprBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (bytes_to_region_sep
  bytes_u64_realloc_eq)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon (LkRepCacheBuf bytes64_length_eq)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
  (lkExprMkSortExtSpec lkExprMkConstExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveExpr_ptr_props)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp
  liveExprIn_liveObjAtH heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase (LiveLevelsIn
  liveLevelsIn_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore (cacheBaseExtD allocMap_er_ins_d
  lkExtFramed_dfs_craw_only kLetD kCallD kJnzTD kJnzED kGrpB0D kGrpED kFD kL0D)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin (lkAlgLe_dec_pin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats (LkNameNatsBound LkLevelNatsBound
  LkExprNatsBound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictLevel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictExprBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyLevel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2PolyExprBase leaked arch imports: {arch.toList}"

/-! ## 1. Public Specification & Core 4-Word DFS Types -/

public section

/-- Exact-RC `LkHeapPin`-preserving spec for `lk_expr_instantiate_lparams` (`0` `LkBaseWorld`!). -/
@[expose] def lkExprInstantiateLParamsPinLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, ep, psp, vsp, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (e : LkExpr) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveExprIn H ep e ∧ LiveLpsIn H psp lps ∧ LiveLevelsIn H vsp lvs ∧
      (∀ v ∈ lvs, v.DepthBounded) ∧
      LkExprNatsBound e ∧ (∀ nm ∈ lps, LkNameNatsBound nm) ∧ (∀ v ∈ lvs, LkLevelNatsBound v) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel lps lvs e rE) → Q (r, ()) m'

/-- Bundled callee environment for inclusive-MPZ `lk_expr_instantiate_lparams`. -/
abbrev LkLInstPinLeEnv (Γ : Env) : Prop :=
  Γ.Has "c0_mheap_realloc" c0MheapReallocSpec ∧
  Γ.Has "c0_mheap_free" c0MheapFreeSpec ∧
  Γ.Has "lk_obj_tag" lkObjTagSpec ∧
  Γ.Has "lk_inc" lkIncSpec ∧
  Γ.Has "lk_dec" lkDecExtCoreSpec ∧
  Γ.Has "lk_ctor_get" lkCtorGetSpec ∧
  Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec ∧
  Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec ∧
  Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec ∧
  Γ.Has "lk_level_instantiate" lkLevelInstantiatePinLeSpec ∧
  Γ.Has "lk_level_list_instantiate" lkLevelListInstantiatePinLeSpec ∧
  Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec ∧
  Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec ∧
  Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec ∧
  Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec ∧
  Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec ∧
  Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32) ∧
  Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32) ∧
  Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec ∧
  Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec ∧
  Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec

private structure EnvP (Γ : Env) : Prop where
  mk ::
  (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
  (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
  (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
  (hInc : Γ.Has "lk_inc" lkIncSpec)
  (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
  (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
  (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
  (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec)
  (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
  (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiatePinLeSpec)
  (hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiatePinLeSpec)
  (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
  (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
  (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
  (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
  (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
  (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
  (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
  (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
  (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
  (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec)

private theorem envP_of_le {Γ : Env} (h : LkLInstPinLeEnv Γ) : EnvP Γ :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21⟩ := h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21⟩

@[expose] def v2LInstFrameStWf (H : LkHeapMap) (lps : List LkName) (lvs : List LkLevel)
    (fr : LkLInstFrameP) : Prop :=
  match fr.orig with
  | .app fn _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ ∃ rf, LiveExprIn H fr.slot2 rf ∧ v2ExprInstRel lps lvs fn rf)
  | .lam _ ty _ _ | .forallE _ ty _ _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ ∃ rt, LiveExprIn H fr.slot2 rt ∧ v2ExprInstRel lps lvs ty rt)
  | .letE _ ty val _ _ =>
    fr.st = 0 ∨
    (fr.st = 1 ∧ ∃ rt, LiveExprIn H fr.slot2 rt ∧ v2ExprInstRel lps lvs ty rt) ∨
    (fr.st = 2 ∧ (∃ rt, LiveExprIn H fr.slot2 rt ∧ v2ExprInstRel lps lvs ty rt) ∧
      (∃ rv, LiveExprIn H fr.slot3 rv ∧ v2ExprInstRel lps lvs val rv))
  | .mdata _ _ | .proj _ _ _ => fr.st = 0
  | _ => False

@[expose] def v2LInstFrameWf (H0 H : LkHeapMap) (lps : List LkName) (lvs : List LkLevel)
    (fr : LkLInstFrameP) : Prop :=
  LiveExprIn H0 fr.origp fr.orig ∧ v2LInstFrameStWf H lps lvs fr

@[expose] def v2LInstFramesOk (H0 H : LkHeapMap) (lps : List LkName) (lvs : List LkLevel)
    (e0 : LkExpr) : List LkLInstFrameP → LkExpr → Prop
  | [], topE => topE = e0
  | fr :: rest, topE =>
    v2LInstFrameWf H0 H lps lvs fr ∧ fr.expectChild = topE ∧
      v2LInstFramesOk H0 H lps lvs e0 rest fr.orig

theorem v2LInstFramesOk_mono_on {H0 H H' : LkHeapMap} {Rbase : BitVec 64 → Nat}
    {lps : List LkName} {lvs : List LkLevel} {e0 : LkExpr} :
    ∀ {frames : List LkLInstFrameP} {topE : LkExpr},
      LkHeapLeOn (HeapReach H (rcSupp (fun q => Rbase q + linstStackRcP frames q))) H H' →
      v2LInstFramesOk H0 H lps lvs e0 frames topE →
      v2LInstFramesOk H0 H' lps lvs e0 frames topE
  | [], _, _, hok => hok
  | fr :: rest, _, hle, ⟨⟨h0, hst⟩, hexp, hrest⟩ => by
    have hcl := heapClosed_reach H (rcSupp (fun q => Rbase q + linstStackRcP (fr :: rest) q))
    have hleRest : LkHeapLeOn
        (HeapReach H (rcSupp (fun q => Rbase q + linstStackRcP rest q))) H H' :=
      hle.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [linstStackRcP] at hq ⊢; omega)
    have hr2 : 1 ≤ fr.st →
        HeapReach H (rcSupp (fun q => Rbase q + linstStackRcP (fr :: rest) q)) fr.slot2 :=
      fun h1 => TwoZoneReach.root (by
        unfold rcSupp; dsimp only [linstStackRcP, LkLInstFrameP.rc]
        rw [ite_eq_left h1]; simp only [rcUnit, ↓reduceIte]; omega)
    have hr3 : 2 ≤ fr.st →
        HeapReach H (rcSupp (fun q => Rbase q + linstStackRcP (fr :: rest) q)) fr.slot3 :=
      fun h2 => TwoZoneReach.root (by
        unfold rcSupp; dsimp only [linstStackRcP, LkLInstFrameP.rc]
        rw [ite_eq_left h2]; simp only [rcUnit, ↓reduceIte]; omega)
    refine ⟨⟨h0, ?_⟩, hexp, v2LInstFramesOk_mono_on hleRest hrest⟩
    dsimp only [v2LInstFrameStWf] at hst ⊢
    cases ho : fr.orig with
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
      rw [ho] at hst; dsimp only at hst ⊢
      rcases hst with h0' | ⟨h1, r1, hl1, hr1⟩
      · exact Or.inl h0'
      · exact Or.inr ⟨h1, r1, liveExprIn_mono_on hle hcl (hr2 (by omega)) hl1, hr1⟩
    | letE _ _ _ _ _ =>
      rw [ho] at hst; dsimp only at hst ⊢
      rcases hst with h0' | ⟨h1, r1, hl1, hr1⟩ | ⟨h2, ⟨r1, hl1, hr1⟩, ⟨r2, hl2, hr2'⟩⟩
      · exact Or.inl h0'
      · exact Or.inr (Or.inl ⟨h1, r1, liveExprIn_mono_on hle hcl (hr2 (by omega)) hl1, hr1⟩)
      · exact Or.inr (Or.inr ⟨h2,
          ⟨r1, liveExprIn_mono_on hle hcl (hr2 (by omega)) hl1, hr1⟩,
          ⟨r2, liveExprIn_mono_on hle hcl (hr3 (by omega)) hl2, hr2'⟩⟩)
    | _ => rw [ho] at hst; exact hst

theorem v2LInstFramesOk_mono {H0 H H' : LkHeapMap} {lps : List LkName} {lvs : List LkLevel}
    {e0 : LkExpr} {frames : List LkLInstFrameP} {topE : LkExpr} (hle : H ⊆_heap H')
    (hok : v2LInstFramesOk H0 H lps lvs e0 frames topE) :
    v2LInstFramesOk H0 H' lps lvs e0 frames topE :=
  v2LInstFramesOk_mono_on (Rbase := fun _ => 0) hle.to_on hok

theorem v2ExtFramed_dfs_full {craw stk : BitVec 64} {ext0 ext : AllocMap}
    {cb : LkRepCacheBuf craw} {H : LkHeapMap} {Rel : LkExpr → LkExpr → Prop}
    {crawCap stkCap : Nat} {bs : List UInt8} {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hstkPos : 0 < stkCap) (hbsLen : bs.length = stkCap)
    (_hstkCraw : stk ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap)
    (hcb : v2RepCacheWfOn cb ext H Rel) :
    LkExtFramed ext (cb.mem ⋆ bytes stk bs ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F) := by
  intro p c hp m1 hm1
  by_cases hps : p = stk
  · rw [hps]
    exact sep_mem_of_left (by fperm hm1 : (bytes stk bs ⋆ _) m1) fun _ hb =>
      region_mem_base (by omega) (hbsLen ▸ bytes_to_region hb)
  · by_cases hpc : p = craw
    · rw [hpc]; unfold LkRepCacheBuf.mem at hm1; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc] at hm1; have h16 := hcb.2.2.2.2.2.1 hc
        cases hsl : cb.slots with
        | nil => rw [hsl] at h16; cases h16
        | cons e0 _ =>
          rw [hsl, lkRepEntriesMem, LkRepEntryVal.atPtr] at hm1
          exact sep_mem_of_left (by fperm hm1 : (cell64 craw e0.key ⋆ _) m1) fun _ hc0 =>
            region_mem_base (by decide) ⟨Int.toBytes 8 _, Int.toBytes_length 8 _, hc0.symm⟩
      · rw [ite_eq_right hc] at hm1
        exact sep_mem_of_left (by fperm hm1 : (region craw 384 ⋆ _) m1)
          (fun _ => region_mem_base (by decide))
    · by_cases hpe : cb.es ≠ craw ∧ p = cb.es
      · rw [hpe.2]; unfold LkRepCacheBuf.mem at hm1; rw [ite_eq_right hpe.1] at hm1
        have hpos : 0 < cb.slots.length := by have := hcb.2.2.1; omega
        cases hsl : cb.slots with
        | nil => rw [hsl] at hpos; cases hpos
        | cons e0 _ =>
          rw [hsl, lkRepEntriesMem, LkRepEntryVal.atPtr] at hm1
          exact sep_mem_of_left (by fperm hm1 : (cell64 cb.es e0.key ⋆ _) m1) fun _ hc0 =>
            region_mem_base (by decide) ⟨Int.toBytes 8 _, Int.toBytes_length 8 _, hc0.symm⟩
      · have hpExt0 : ext0 p = some c := by
          have h1 : (cacheBaseExtD craw cb ext) p = some c := by
            unfold cacheBaseExtD; by_cases hc : cb.es = craw
            · rw [ite_eq_left hc]; exact hp
            · rw [ite_eq_right hc]; unfold AllocMap.erase
              rw [ite_eq_right (fun heq => hpe ⟨hc, heq⟩)]; exact hp
          rw [hbase, AllocMap.insert_ne _ hps, AllocMap.insert_ne _ hpc] at h1; exact h1
        exact sep_mem_of_left (by fperm hm1 : (F ⋆ _) m1) (fun _ hF => hFr0 p c hpExt0 _ hF)

private theorem v2CacheBaseExtD_realloc_stk {craw stk np : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {H : LkHeapMap} {Rel : LkExpr → LkExpr → Prop}
    {crawCap stkCap newCap : Nat}
    (hne : stk ≠ craw) (hnone0 : ext0 stk = none) (hwf : v2RepCacheWfOn cb ext H Rel)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap)
    (hnpNone : (ext.erase stk) np = none) :
    np ≠ craw ∧ ext0 np = none ∧
    (cb.es ≠ craw → ((ext.erase stk).insert np newCap) cb.es = ext cb.es) ∧
    cacheBaseExtD craw cb ((ext.erase stk).insert np newCap) =
      (ext0.insert craw crawCap).insert np newCap := by
  obtain ⟨hpres, her⟩ := cacheBaseExtD_er_stk_p hne hnone0 hbase
  unfold cacheBaseExtD at her
  have hcrawSome : (ext.erase stk) craw = some crawCap := by
    have h1 : (if cb.es = craw then ext.erase stk else (ext.erase stk).erase cb.es) craw =
        some crawCap := by rw [her]; exact AllocMap.insert_self ext0 craw crawCap
    by_cases hc : cb.es = craw
    · rwa [ite_eq_left hc] at h1
    · rw [ite_eq_right hc] at h1; unfold AllocMap.erase at h1
      rwa [ite_eq_right (Ne.symm hc)] at h1
  have hnpCraw : np ≠ craw := fun h => by subst h; rw [hcrawSome] at hnpNone; cases hnpNone
  have hnpEs : cb.es ≠ craw → np ≠ cb.es := fun hc heq => by
    subst heq; have hs := (hwf.2.2.2.2.2.2.1 hc).2.2
    rw [hpres hc, hs] at hnpNone; cases hnpNone
  have hnpExt0 : ext0 np = none := by
    have h1 : (if cb.es = craw then ext.erase stk else (ext.erase stk).erase cb.es) np = none := by
      by_cases hc : cb.es = craw
      · rwa [ite_eq_left hc]
      · rw [ite_eq_right hc]; unfold AllocMap.erase; rwa [ite_eq_right (hnpEs hc)]
    rw [her, AllocMap.insert_ne _ hnpCraw] at h1; exact h1
  refine ⟨hnpCraw, hnpExt0, fun hc => by
    rw [AllocMap.insert_ne _ (Ne.symm (hnpEs hc))]; exact hpres hc,
    ?_⟩
  unfold cacheBaseExtD; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc]; rw [ite_eq_left hc] at her; rw [her]
  · rw [ite_eq_right hc]; rw [ite_eq_right hc] at her
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqe : q = cb.es
    · subst hqe; rw [ite_eq_left rfl, ite_eq_right (Ne.symm (hnpEs hc))]
      have h1 := congrFun her cb.es; simp [AllocMap.erase, AllocMap.insert] at h1; exact h1
    · rw [ite_eq_right hqe]
      by_cases hqn : q = np
      · subst hqn; simp
      · rw [ite_eq_right hqn, ite_eq_right hqn]
        have h1 := congrFun her q; simp [AllocMap.erase, hqe] at h1; exact h1

@[expose] def LkLInstLoopInvLe {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (lps : List LkName) (lvs : List LkLevel)
    (st : LkLInstLoopStP craw) : Prop :=
  LkHeapPin H0 st.H ∧
  LkAlgHeapInvLe M st.H (linstTotalRcP R0 st.cb st.frames st.oom st.hasRes st.res) ∧
  st.stk ≠ 0#64 ∧ st.stk ≠ craw ∧ ext0 st.stk = none ∧
  cacheBaseExtD craw st.cb st.ext = (ext0.insert craw crawCap).insert st.stk st.stkCap ∧
  v2RepCacheWfOn st.cb st.ext st.H (v2ExprInstRel lps lvs) ∧
  (∀ ent ∈ st.cb.slots, ent.key ≠ 0#64 → ∃ e, LiveExprIn H0 ent.key e) ∧
  st.frames.length = st.top.toNat ∧ st.top.toNat ≤ st.cap.toNat ∧
  0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  32 * st.cap.toNat ≤ st.stkCap ∧ st.stkCap < 2 ^ 64 ∧ st.stk.toNat + st.stkCap < 2 ^ 64 ∧
  32 * st.frames.length + st.tail.length = st.stkCap ∧
  (st.oom = 0#32 ∨ st.oom = 1#32) ∧ (∀ fr ∈ st.frames, fr.st ≤ 2) ∧
  (st.oom = 0#32 → (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
    v2LInstFramesOk H0 st.H lps lvs e0 st.frames st.topE ∧
    (st.hasRes = 0#32 → LiveExprIn H0 st.cur st.topE) ∧
    (st.hasRes = 1#32 → ∃ rE, LiveExprIn st.H st.res rE ∧ v2ExprInstRel lps lvs st.topE rE))

@[expose] def LkLInstLoopMemP {craw : BitVec 64} (rt : BitVec 64) (F1 : Mem 64 → Prop)
    (st : LkLInstLoopStP craw) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
    bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆ F1

@[expose] def LkLInstBrkInvLe {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (lps : List LkName) (lvs : List LkLevel)
    (st : LkLInstLoopStP craw) : Prop :=
  LkLInstLoopInvLe M H0 R0 ext0 crawCap e0 lps lvs st ∧
  (st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32 ∧
    ∃ rE, LiveExprIn st.H st.res rE ∧ v2ExprInstRel lps lvs e0 rE)

abbrev LInstContOkLe {craw : BitVec 64} (M : Nat) (rt : BitVec 64) (H0 : LkHeapMap)
    (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (lps : List LkName)
    (lvs : List LkLevel) (F1 : Mem 64 → Prop) (st : LkLInstLoopStP craw)
    (K : Cont LInstLoopTsP) : Prop :=
  ∀ (st' : LkLInstLoopStP craw) m', st'.meas < st.meas →
    LkLInstLoopInvLe M H0 R0 ext0 crawCap e0 lps lvs st' →
    LkLInstLoopMemP rt F1 st' m' → K st'.proj m'

abbrev LInstAscContOkLe {craw : BitVec 64} (M : Nat) (rt : BitVec 64) (H0 : LkHeapMap)
    (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (lps : List LkName)
    (lvs : List LkLevel) (F1 : Mem 64 → Prop) (st : LkLInstLoopStP craw)
    (K : Cont LInstAscTsP) : Prop :=
  ∀ (st' : LkLInstLoopStP craw) m', st'.meas < st.meas →
    LkLInstLoopInvLe M H0 R0 ext0 crawCap e0 lps lvs st' →
    LkLInstLoopMemP rt F1 st' m' → st'.cap = st.cap → st'.stk = st.stk →
    K (st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m'

end

private theorem opEq_eq (t : Ty) : OpCode.eq t = .cmp .eq t t.mask rfl := rfl
private theorem opNe_eq (t : Ty) : OpCode.ne t = .cmp .ne t t.mask rfl := rfl
private theorem opUlt_eq (t : Ty) : OpCode.ult t = .cmp .ult t t.mask rfl := rfl
private theorem opUle_eq (t : Ty) : OpCode.ule t = .cmp .ule t t.mask rfl := rfl
private theorem opUgt_eq (t : Ty) : OpCode.ugt t = .cmp .ugt t t.mask rfl := rfl
private theorem opUge_eq (t : Ty) : OpCode.uge t = .cmp .uge t t.mask rfl := rfl
private theorem lift1_bits {f : ∀ {n}, BitVec n → BitVec n} {g} {n} (a : BitVec n) :
    lift1 f g (.bits n) a = f a := rfl
private theorem lift2_bits {f : ∀ {n}, BitVec n → BitVec n → BitVec n} {g} {n} (a b : BitVec n) :
    lift2 f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bits {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} {n} (a b : BitVec n) :
    liftCmp f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bool {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} (a b : Bool) :
    liftCmp f g .bool a b = g a b := rfl
private theorem wpu_dec_f (p : Prop) [Decidable p] : (decide p = false) = ¬p :=
  propext decide_eq_false_iff_not
private theorem wpu_beq_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = true) = (a = b) := propext beq_iff_eq
private theorem wpu_bne_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = true) = (a ≠ b) := propext bne_iff_ne
private theorem wpu_beq_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = false) = (a ≠ b) := propext beq_eq_false_iff_ne
private theorem wpu_bne_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = false) = (a = b) := propext bne_eq_false_iff_eq
private theorem wpu_not_t (b : Bool) : ((!b) = true) = (b = false) := by cases b <;> simp
private theorem wpu_ex_l {α : Sort _} {a' : α} {p : α → Prop} :
    (∃ a, a' = a ∧ p a) = p a' := propext exists_eq_left'

local fc_simp_set! wpe := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq,
  wp_let_select_eq, wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  opEq_eq, opNe_eq, opUlt_eq, opUle_eq, opUgt_eq, opUge_eq,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq,
  evalBits_ugt_eq, evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne,
  lift1_bits, lift2_bits, liftCmp_bits, liftCmp_bool, shl_three,
  cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, wpu_ex_l,
  decide_eq_true_eq, wpu_dec_f, wpu_beq_t, wpu_bne_t, ne_eq,
  wpu_not_t, wpu_beq_f, wpu_bne_f, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩
private theorem jnz_ne_t {α : Type} {a b : α} {A B : Prop} (h : a ≠ b) (ha : A) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun _ => ha, fun heq => absurd heq h⟩
private theorem jnz_ne_f {α : Type} {a b : α} {A B : Prop} (h : a = b) (hb : B) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun hne => absurd h hne, fun _ => hb⟩
private theorem wpCall {Γ : Env} {as bs cs : List Ty} {nm : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont cs} {m : Mem 64} {Q : Post cs}
    {X : XPost} (h : Γ.Has nm S) (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call nm xs k) m := wp_call_of_spec xs k (h _ _ _ _ hs)
private theorem wp_fwd_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

public section

public section

theorem liveExpr_objTag_spec_le {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (lkExprTagP e, ()) m) : lkObjTagSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  cases e <;> first
    | (rcases he with ⟨_, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ)
    | (rcases he with ⟨_, _, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ)
    | (rcases he with ⟨_, _, _, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ)
    | (rcases he with ⟨_, _, _, _, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ)

theorem liveCtor_get_spec_le {M : Nat} {rt p : BitVec 64} {tag : Nat} {idx : BitVec 32}
    {objs : List (BitVec 64)} {sc : List UInt8} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hi : idx.toNat < objs.length) (hQ : Q (objs[idx.toNat]'hi, ()) m) :
    lkCtorGetSpec (p, idx, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨Fi, hFi⟩ := liveCtor_field_cell64 hinv hc (i := idx.toNat) hi
  refine ⟨objs[idx.toNat]'hi, Fi, ?_, hQ⟩
  have hoff : p + 8#64 + (idx.setWidth 64 <<< 3) = p + BitVec.ofNat 64 (8 + idx.toNat * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt : idx.toNat < 2 ^ 32 := idx.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx.toNat * 2 ^ 3 < 2 ^ 64)]
  rw [hoff]; exact hFi

end

/-! ## 3. OOM Cleanup / Final Teardown (`lk_linst_after_loop_pin_le_wp`) -/

private theorem linst_after_stk_framed {craw : BitVec 64} {ext0 ext : AllocMap}
    {cb : LkRepCacheBuf craw} {H : LkHeapMap} {Rel : LkExpr → LkExpr → Prop} {crawCap : Nat}
    {F : Mem 64 → Prop} (hFr0 : LkExtFramed ext0 F)
    (her : cacheBaseExtD craw cb ext = ext0.insert craw crawCap)
    (hcb : v2RepCacheWfOn cb ext H Rel) :
    LkExtFramed ext (cb.mem ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F) := by
  intro p c hp m1 hm1
  by_cases hpc : p = craw
  · rw [hpc]; unfold LkRepCacheBuf.mem at hm1; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm1; have h16 := hcb.2.2.2.2.2.1 hc
      cases hsl : cb.slots with
      | nil => rw [hsl] at h16; cases h16
      | cons e0 _ =>
        rw [hsl, lkRepEntriesMem, LkRepEntryVal.atPtr] at hm1
        exact sep_mem_of_left (by fperm hm1 : (cell64 craw e0.key ⋆ _) m1) fun _ hc0 =>
          region_mem_base (by decide) ⟨Int.toBytes 8 _, Int.toBytes_length 8 _, hc0.symm⟩
    · rw [ite_eq_right hc] at hm1
      exact sep_mem_of_left (by fperm hm1 : (region craw 384 ⋆ _) m1)
        (fun _ => region_mem_base (by decide))
  · by_cases hpe : cb.es ≠ craw ∧ p = cb.es
    · rw [hpe.2]; unfold LkRepCacheBuf.mem at hm1; rw [ite_eq_right hpe.1] at hm1
      have hpos : 0 < cb.slots.length := by have := hcb.2.2.1; omega
      cases hsl : cb.slots with
      | nil => rw [hsl] at hpos; cases hpos
      | cons e0 _ =>
        rw [hsl, lkRepEntriesMem, LkRepEntryVal.atPtr] at hm1
        exact sep_mem_of_left (by fperm hm1 : (cell64 cb.es e0.key ⋆ _) m1) fun _ hc0 =>
          region_mem_base (by decide) ⟨Int.toBytes 8 _, Int.toBytes_length 8 _, hc0.symm⟩
    · have hpExt0 : ext0 p = some c := by
        have h1 : (cacheBaseExtD craw cb ext) p = some c := by
          unfold cacheBaseExtD; by_cases hc : cb.es = craw
          · rw [ite_eq_left hc]; exact hp
          · rw [ite_eq_right hc]; unfold AllocMap.erase
            rw [ite_eq_right (fun heq => hpe ⟨hc, heq⟩)]; exact hp
        rw [her, AllocMap.insert_ne _ hpc] at h1; exact h1
      exact sep_mem_of_left (by fperm hm1 : (F ⋆ _) m1) (fun _ hF => hFr0 p c hpExt0 _ hF)

private theorem linst_after_stk_free_step {Γ : Env} {M : Nat} {rt craw : BitVec 64}
    {H0 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {st : LkLInstLoopStP craw}
    {res' : BitVec 64} {Hc : LkHeapMap} {frs' : List LkLInstFrameP} {tl' : List UInt8}
    {m1 : Mem 64}
    (env : EnvP Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hcraw0 : craw ≠ 0#64) (hcrawNone : ext0 craw = none)
    (hcrawLe : 408 ≤ crawCap) (hcrawLt : crawCap < 2 ^ 64)
    (hstk0 : st.stk ≠ 0#64) (hstkCraw : st.stk ≠ craw) (hstkNone : ext0 st.stk = none)
    (hstkPos : 0 < st.stkCap) (hbase : cacheBaseExtD craw st.cb st.ext =
      (ext0.insert craw crawCap).insert st.stk st.stkCap)
    (hcbWfC : v2RepCacheWfOn st.cb st.ext Hc (v2ExprInstRel lps lvs))
    (hPinC : LkHeapPin H0 Hc)
    (hStC : LkAlgHeapInvLe M Hc
      (fun q => (if res' = 0#64 then R q else rcAdd1 R res' q) + lkRepSlotRc st.cb.slots q))
    (hlen' : 32 * frs'.length + tl'.length = st.stkCap)
    (hres' : res' ≠ 0#64 → ∃ rE, LiveExprIn Hc res' rE ∧ v2ExprInstRel lps lvs e0 rE)
    (hm1 : (LkTwoZoneExtInv rt Hc LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWordsP frs'.reverse) ++ tl') ⋆
      (region (craw + 408#64) (crawCap - 408) ⋆ F)) m1)
    (hQ0 : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel lps lvs e0 rE) → Q (r, ()) m') :
    wp Γ Q X
      (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var st.stk, ()) fun _ =>
       .call "lk_rep_cache_destroy" (as := [i64, i64]) (bs := []) (.var rt, .var craw, ()) fun _ =>
       .call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var craw, ()) fun _ =>
       .ret (.var res', ())) m1 := by
  let F2 := region (craw + 408#64) (crawCap - 408) ⋆ F
  obtain ⟨hstkSome, _⟩ := cacheBaseExtD_stk_some_p hstkCraw hbase
  obtain ⟨hcbPres, heraseBase⟩ := cacheBaseExtD_er_stk_p hstkCraw hstkNone hbase
  have hbsLen : (bytes64 (linstFramesWordsP frs'.reverse) ++ tl').length = st.stkCap := by
    rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]; omega
  have hcbEr := v2RepCacheWfOn_mono_ext (LkHeapLe.refl Hc) hcbPres hcbWfC
  have hFrAfterStk := linst_after_stk_framed hFr0 heraseBase hcbEr
  refine wpCall env.hFree <| by
    dsimp only [vals, Arg.val]
    exact lkTwoZoneExt_free_buf hstk0 hstkPos hstkSome hFrAfterStk
      (by
        have hr := bytes_to_region_sep (A := LkTwoZoneExtInv rt Hc LkPersistMap.empty st.ext)
          (B := st.cb.mem ⋆ F2) hbsLen (by fperm hm1)
        fperm hr) fun m2 hm2 => by
      let Rfin : BitVec 64 → Nat := if res' = 0#64 then R else rcAdd1 R res'
      have hRge : ∀ q, R q ≤ Rfin q := fun q => by
        by_cases hr : res' = 0#64 <;> simp [Rfin, hr, rcAdd1]
      have hFrDes : LkExtFramed (if st.cb.es = craw then st.ext.erase st.stk
          else (st.ext.erase st.stk).erase st.cb.es) (region craw 408 ⋆ F2) := by
        rw [show (if st.cb.es = craw then st.ext.erase st.stk
            else (st.ext.erase st.stk).erase st.cb.es) = ext0.insert craw crawCap from heraseBase]
        intro p c hp m1 hm1'
        exact lkExtFramed_dfs_craw_only (craw := craw) (crawCap := crawCap) hFr0 p c hp m1
          (by dsimp only [F2] at hm1'; fperm hm1')
      apply wp_call_of_spec; apply env.hRepDes; dsimp only [vals, Arg.val]
      refine v2RepCacheBuf_le_destroy hFrDes hPinBase hPinC hRge
        (by
          have hEq : (fun q => (if res' = 0#64 then R q else rcAdd1 R res' q) +
              lkRepSlotRc st.cb.slots q) = (fun q => Rfin q + lkRepSlotRc st.cb.slots q) := by
            funext q; by_cases hr : res' = 0#64 <;> simp [Rfin, hr]
          exact hEq ▸ hStC)
        hcbEr (by fperm hm2) fun H3 m3 hPin3 hleC3 hSt3 hm3 => ?_
      rw [show (if st.cb.es = craw then st.ext.erase st.stk
          else (st.ext.erase st.stk).erase st.cb.es) =
            ext0.insert craw crawCap from heraseBase] at hm3
      apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self ext0 craw crawCap)
        (by rw [allocMap_er_ins_d hcrawNone]; exact hFr0)
        (region_craw_rejoin_p hcrawLe hcrawLt (by fperm hm3)) fun m4 hm4 => ?_
      rw [allocMap_er_ins_d hcrawNone] at hm4
      exact FC.Head.head_wp_ret rfl (hQ0 res' H3 m4 hPin3 hSt3 hm4 fun hrNe =>
        let ⟨rE, hrL, hrRel⟩ := hres' hrNe
        ⟨rE, liveExprIn_mono_on hleC3 (heapClosed_reach Hc _)
          (TwoZoneReach.root (by unfold rcSupp; simp [Rfin, hrNe, rcAdd1])) hrL, hrRel⟩)

public section

/-- OOM unwind (`lk_dec` slots 2/3) + `c0_mheap_free(stk)` + `lk_rep_cache_destroy` +
`c0_mheap_free(craw)` for `lk_expr_instantiate_lparams_pin_wp`. -/
theorem lk_linst_after_loop_pin_le_wp {Γ : Env} {M : Nat}
    {rt pool e0p psp vsp craw sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {B : Cont LInstLoopTsP}
    {st : LkLInstLoopStP craw} {m : Mem 64}
    (envL : LkLInstPinLeEnv Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hcraw0 : craw ≠ 0#64) (hcrawNone : ext0 craw = none)
    (hcrawLe : 408 ≤ crawCap) (hcrawLt : crawCap < 2 ^ 64)
    (hQ0 : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel lps lvs e0 rE) → Q (r, ()) m')
    (hbrk : LkLInstBrkInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hm : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m) :
    wp Γ Q X (linstAfterExprP rt pool e0p psp vsp craw sraw B st.proj) m := by
  have env := envP_of_le envL
  rcases hbrk with ⟨⟨hPin, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys0, hflen, _,
    hcapPos, _, hstkCapLe, hstkCapLt, _, htotLen, hoomOr, hstLe, _⟩, hokDone⟩
  let F2 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hstkPos : 0 < st.stkCap := by omega
  simp only [linstAfterExprP, linstLoopRootP, kFD, kL0D, kLetD, kCallD, kJnzED, kGrpB0D, kGrpED,
    lk_expr_instantiate_lparams_body, Blocks.get, LkLInstLoopStP.proj, ↓reduceDIte]
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkHeapMap × List LkLInstFrameP × List UInt8)
    (fun a => (a.1, a.2.1, ()))
    (fun a m1 => let (_, res', Hc, frs', tl') := a
      LkHeapPin H0 Hc ∧ v2RepCacheWfOn st.cb st.ext Hc (v2ExprInstRel lps lvs) ∧
      LkAlgHeapInvLe M Hc (fun q => (if res' = 0#64 then R q else rcAdd1 R res' q) +
        lkRepSlotRc st.cb.slots q) ∧
      32 * frs'.length + tl'.length = st.stkCap ∧
      (res' ≠ 0#64 → ∃ rE, LiveExprIn Hc res' rE ∧ v2ExprInstRel lps lvs e0 rE) ∧
      (LkTwoZoneExtInv rt Hc LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (linstFramesWordsP frs'.reverse) ++ tl') ⋆ F2) m1) ?_ ?_
  · rintro _Jd ⟨_, res', Hc, frs', tl'⟩ m1 ⟨hPinC, hcbC, hStC, hlen', hres', hm1⟩
    dsimp only [Blocks.get]
    exact linst_after_stk_free_step env hFr0 hPinBase hcraw0 hcrawNone hcrawLe hcrawLt
      hstk0 hstkCraw hstkNone hstkPos hbase hcbC hPinC hStC hlen' hres' hm1 hQ0
  · intro Jd hJd; rcases hoomOr with hoom0 | hoom1
    · rw [hoom0]; obtain ⟨hfrNil, hhr1, rE, hresL, hresRel⟩ := hokDone hoom0
      have hresNe : st.res ≠ 0#64 := (liveExpr_ptr_props hresL).1
      have hRcEq : linstTotalRcP R st.cb st.frames 0#32 st.hasRes st.res =
          (fun q => (if st.res = 0#64 then R q else rcAdd1 R st.res q) +
            lkRepSlotRc st.cb.slots q) := by
        funext q; simp only [linstTotalRcP, hfrNil, linstStackRcP, hhr1, and_self, ↓reduceIte,
          ite_eq_right hresNe, rcAdd1, rcUnit]; by_cases h : q = st.res <;> simp [h] <;> omega
      fsimp [wpe]
      exact jnz_ne_f rfl (hJd (st.top, st.res, st.H, st.frames, st.tail) m
        ⟨hPin, hcbWf, hRcEq ▸ (hoom0 ▸ hSt), htotLen, fun _ => ⟨rE, hresL, hresRel⟩, hm⟩)
    · rw [hoom1]; fsimp [wpe]; refine jnz_ne_t (by decide) ?_
      have hRcInit : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
          (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP st.frames q) := by
        funext q; simp [linstTotalRcP, hoom1]
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × LkHeapMap × List LkLInstFrameP × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun a => let (tp, Hc, frs, tl) := a
          LkHeapPin H0 Hc ∧ v2RepCacheWfOn st.cb st.ext Hc (v2ExprInstRel lps lvs) ∧
          LkAlgHeapInvLe M Hc (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP frs q) ∧
          frs.length = tp.toNat ∧ 32 * frs.length + tl.length = st.stkCap ∧
          (∀ fr ∈ frs, fr.st ≤ 2))
        (fun a => let (_, Hc, frs, tl) := a
          LkTwoZoneExtInv rt Hc LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
            bytes st.stk (bytes64 (linstFramesWordsP frs.reverse) ++ tl) ⋆ F2) emp
        (fun _L hL => hL (st.top, st.H, st.frames, st.tail) m
          ⟨hPin, hcbWf, hRcInit ▸ hSt, hflen, htotLen, hstLe⟩ (by rw [sep_emp]; exact hm))
        fun _L ⟨tp, Hc, frs, tl⟩ m1 ⟨hPin1, hcb1, hSt1, hfl1, htl1, hle1⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; dsimp only [Blocks.get] at hfl1 htl1 ⊢
      cases frs with
      | nil =>
        have htp0 : tp = 0#64 := BitVec.eq_of_toNat_eq (by simp at hfl1; exact hfl1.symm)
        subst htp0; fsimp [wpe]
        exact jnz_f (by decide) (hJd (0#64, 0#64, Hc, [], tl) m1
          ⟨hPin1, hcb1, by simpa [linstStackRcP] using hSt1, htl1, fun h => absurd rfl h, hm1⟩)
      | cons fr rest =>
        simp only [List.length_cons] at hfl1 htl1
        obtain ⟨htpSub, htlPop⟩ := linst_pop_arith_p (fr := fr) hfl1 htl1
        have hgt : (0#64 : BitVec 64).ult tp = true := by unfold BitVec.ult; simp; omega
        have hfitL : 32 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
        have haddr1 := bv64_word4_off_p st.stk (tp - 1#64) 1; rw [htpSub] at haddr1
        have haddr2 := bv64_word4_off_p st.stk (tp - 1#64) 2; rw [htpSub] at haddr2
        have haddr3 := bv64_word4_off_p st.stk (tp - 1#64) 3; rw [htpSub] at haddr3
        have hbsLen1 : (bytes64 (linstFramesWordsP (fr :: rest).reverse) ++ tl).length =
            st.stkCap := by
          rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]
          simp only [List.length_cons]; omega
        have hfrLe2 := hle1 fr List.mem_cons_self
        fsimp [wpe]; refine jnz_t hgt ?_
        refine stk4_load_word_p 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL
          (by fperm hm1) haddr1 ?_
        -- First slot check: `st >= 1` -> `lk_dec(slot2)`
        refine wp_join_state0 (α := LkHeapMap) (fun H2 m2 =>
          LkHeapPin H0 H2 ∧ v2RepCacheWfOn st.cb st.ext H2 (v2ExprInstRel lps lvs) ∧
          LkAlgHeapInvLe M H2 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q +
            if 2 ≤ fr.st then rcUnit fr.slot3 q else 0) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
            bytes st.stk (bytes64 (linstFramesWordsP (fr :: rest).reverse) ++ tl) ⋆ F2) m2)
          (fun _ H2 m2 ⟨hPin2, hcb2, hSt2, hm2⟩ => by
            -- Second slot check: `st >= 2` -> `lk_dec(slot3)`
            refine wp_join_state0 (α := LkHeapMap) (fun H3 m3 =>
              LkHeapPin H0 H3 ∧ v2RepCacheWfOn st.cb st.ext H3 (v2ExprInstRel lps lvs) ∧
              LkAlgHeapInvLe M H3 (fun q => R q + lkRepSlotRc st.cb.slots q +
                linstStackRcP rest q) ∧
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
                bytes st.stk (bytes64 (linstFramesWordsP (fr :: rest).reverse) ++ tl) ⋆ F2) m3)
              (fun _ H3 m3 ⟨hPin3, hcb3, hSt3, hm3⟩ => by
                rw [bytes64_linst_pop_p] at hm3
                exact ih (tp - 1#64, H3, rest, bytes64 fr.words ++ tl) m3 (by simp)
                  ⟨hPin3, hcb3, hSt3, htpSub.symm, htlPop,
                    fun f hf => hle1 f (List.mem_cons_of_mem fr hf)⟩ (by rw [sep_emp]; exact hm3))
              fun J2 hJ2 => ?_
            fsimp [wpe]; by_cases hge2 : 2 ≤ fr.st
            · have hule2 : (2#64 : BitVec 64).ule (BitVec.ofNat 64 fr.st) = true := by
                unfold BitVec.ule; simp [Nat.mod_eq_of_lt (by omega : fr.st < 2 ^ 64), hge2]
              refine jnz_t hule2 ?_
              refine stk4_load_word_p 3 fr.slot3 (by decide) rfl hfitL (by fperm hm2) haddr3 ?_
              have hFr2 := v2ExtFramed_dfs_full hFr0 hstkPos hbsLen1 hstkCraw hbase hcb2
              have hSt2' : LkAlgHeapInvLe M H2
                  (rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q)
                    fr.slot3) := by
                have hEq : (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q +
                    if 2 ≤ fr.st then rcUnit fr.slot3 q else 0) =
                    rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q)
                      fr.slot3 := by funext q; simp [ite_eq_left hge2, rcAdd1, rcUnit]
                exact hEq ▸ hSt2
              exact wpCall env.hDec <| lkAlgLe_dec_pin hFr2 hPinBase hPin2 (fun q => by omega)
                hSt2' (by fperm hm2) fun _ H3 m3 hPin3 hle23 _ hSt3 hm3 =>
                hJ2 H3 m3 ⟨hPin3,
                  v2RepCacheWfOn_mono_pin hSt2'.1 hPin2 hPin3
                    (R := fun q => R q + linstStackRcP rest q)
                    (hle23.anti (heapReach_mono_root fun q hq => by
                      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hcbKeys0 hcb2,
                  hSt3, by fperm hm3⟩
            · have hule2 : (2#64 : BitVec 64).ule (BitVec.ofNat 64 fr.st) = false := by
                unfold BitVec.ule; simp [Nat.mod_eq_of_lt (by omega : fr.st < 2 ^ 64), hge2]
              exact jnz_f hule2 (hJ2 H2 m2 ⟨hPin2, hcb2, by simpa [hge2] using hSt2, hm2⟩))
          fun J1 hJ1 => ?_
        fsimp [wpe]; by_cases hge1 : 1 ≤ fr.st
        · have hule1 : (1#64 : BitVec 64).ule (BitVec.ofNat 64 fr.st) = true := by
            unfold BitVec.ule; simp [Nat.mod_eq_of_lt (by omega : fr.st < 2 ^ 64), hge1]
          refine jnz_t hule1 ?_
          refine stk4_load_word_p 2 fr.slot2 (by decide) rfl hfitL (by fperm hm1) haddr2 ?_
          have hFr1 := v2ExtFramed_dfs_full hFr0 hstkPos hbsLen1 hstkCraw hbase hcb1
          have hSt1' : LkAlgHeapInvLe M Hc (rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q +
              linstStackRcP rest q + if 2 ≤ fr.st then rcUnit fr.slot3 q else 0) fr.slot2) := by
            have hEq : (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP (fr :: rest) q) =
                rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q +
                  if 2 ≤ fr.st then rcUnit fr.slot3 q else 0) fr.slot2 := by
              funext q
              simp only [linstStackRcP, LkLInstFrameP.rc, ite_eq_left hge1, rcAdd1, rcUnit]
              by_cases h : q = fr.slot2 <;> simp [h] <;> omega
            exact hEq ▸ hSt1
          exact wpCall env.hDec <| lkAlgLe_dec_pin hFr1 hPinBase hPin1 (fun q => by omega)
            hSt1' (by fperm hm1) fun _ H2 m2 hPin2 hle12 _ hSt2 hm2 =>
            hJ1 H2 m2 ⟨hPin2,
              v2RepCacheWfOn_mono_pin hSt1'.1 hPin1 hPin2
                (R := fun q =>
                  R q + linstStackRcP rest q + if 2 ≤ fr.st then rcUnit fr.slot3 q else 0)
                (hle12.anti (heapReach_mono_root fun q hq => by
                  unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hcbKeys0 hcb1,
              hSt2, by fperm hm2⟩
        · have hule1 : (1#64 : BitVec 64).ule (BitVec.ofNat 64 fr.st) = false := by
            unfold BitVec.ule; simp [Nat.mod_eq_of_lt (by omega : fr.st < 2 ^ 64), hge1]
          have hSt1' : LkAlgHeapInvLe M Hc (fun q => R q + lkRepSlotRc st.cb.slots q +
              linstStackRcP rest q + if 2 ≤ fr.st then rcUnit fr.slot3 q else 0) := by
            have hEq : (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP (fr :: rest) q) =
                (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q +
                  if 2 ≤ fr.st then rcUnit fr.slot3 q else 0) := by
              funext q; simp only [linstStackRcP, LkLInstFrameP.rc, ite_eq_right hge1]; omega
            exact hEq ▸ hSt1
          exact jnz_f hule1 (hJ1 Hc m1 ⟨hPin1, hcb1, hSt1', hm1⟩)

end

/-! ## 4. Full Descent WP (`sort`, `const`, cache, & 4-word push/realloc) -/

private theorem linst_inc_res_pin_wp {Γ : Env} {M : Nat} {rt craw ep : BitVec 64}
    {H0 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {st : LkLInstLoopStP craw} {m : Mem 64} {K : Cont LInstLoopTsP}
    (env : EnvP Γ)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hep : ∃ rE, LiveExprIn st.H ep rE ∧ v2ExprInstRel lps lvs st.topE rE)
    (hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ F))) m)
    (hK : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st K) :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var ep, ()) fun _ =>
      .jump K (.var st.cap, .var st.stk, .var st.top, .var st.cur, .imm 1, .var ep, .var st.oom,
        ())) m := by
  rcases hinv with ⟨hPin, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys0, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0
  rcases hep with ⟨rE, hepL, hepRel⟩
  exact wpCall env.hInc <| lkAlgLe_inc hSt (liveExprIn_liveObjAtH hepL) hm_w fun m1 hle1 hSt1 hm1 =>
    hK { st with hasRes := 1#32, res := ep, H := st.H.incAtN ep 1 } m1
      (by dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr0]
          have := lkExprInstLPWorkP_ge2 st.topE; simp; omega)
      ⟨lkHeapPin_incAtN ep hPin,
       by
         have hEq : rcAdd1 (linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res) ep =
             linstTotalRcP R st.cb st.frames st.oom 1#32 ep := by
           funext q; simp only [linstTotalRcP, hoom0, hhr0, rcAdd1, rcUnit]
           by_cases h : q = ep <;> simp [h] <;> omega
         exact hEq ▸ hSt1,
       hstk0, hstkCraw, hstkNone, hbase, v2RepCacheWfOn_mono_ext hle1 (fun _ => rfl) hcbWf,
       hcbKeys0, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen,
       Or.inl hoom0, hstLe,
       fun _ => ⟨Or.inr rfl, v2LInstFramesOk_mono hle1 hfrs, (fun h => by cases h),
         fun _ => ⟨rE, liveExprIn_mono hle1 hepL, hepRel⟩⟩⟩
      (by unfold LkLInstLoopMemP; dsimp only; fperm hm1)

private theorem linst_leaf_post_mk_pin_wp {Γ : Env} {M : Nat} {rt craw out : BitVec 64}
    {H0 H1 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {st : LkLInstLoopStP craw} {m1 : Mem 64}
    {J : Cont [i32, i64, i32]}
    (env : EnvP Γ) (hFr0 : LkExtFramed ext0 F)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hPin1 : LkHeapPin H0 H1) (hcbWf1 : v2RepCacheWfOn st.cb st.ext H1 (v2ExprInstRel lps lvs))
    (hfrs1 : v2LInstFramesOk H0 H1 lps lvs e0 st.frames st.topE)
    (hSt1 : LkAlgHeapInvLe M H1 (if out = 0#64 then
        linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res
      else linstTotalRcP R st.cb st.frames 0#32 1#32 out))
    (hout : out ≠ 0#64 → ∃ rE, LiveExprIn H1 out rE ∧ v2ExprInstRel lps lvs st.topE rE)
    (hm1 : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F)
      { st with H := H1 } m1)
    (hJ : ∀ (st' : LkLInstLoopStP craw) m', st'.meas < st.meas →
      LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st' →
      LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st' m' →
      st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
      J (st'.hasRes, st'.res, st'.oom, ()) m') :
    wp Γ Q X
      (.group (sig := [[i32, i32]])
        (fun _ => .cons (fun p => .jump J (.var p.fst, .var out, .var p.snd.fst, ())) .nil)
        fun Jm =>
        .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                args := (.var out, .imm 0, ()) } fun p =>
          .jnz (.var p.fst) (.jump Jm.fst (.var st.hasRes, .imm 1, ()))
            (.group (sig := [[]]) (fun _ => .cons (fun _ =>
              .jump Jm.fst (.imm 1, .var st.oom, ())) .nil) fun Jc =>
              .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var st.cur, ()) fun pu =>
              .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                      args := (.var pu.fst, .imm 0, ()) } fun pc =>
              .jnz (.var pc.fst)
                (.call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64]) (bs := [i64])
                  (.var rt, .var craw, .var st.cur, .imm 0, .var out, ()) fun _ => .jump Jc.fst ())
                (.jump Jc.fst ()))) m1 := by
  rcases hinv with ⟨_, _, hstk0, hstkCraw, hstkNone, hbase, _, hcbKeys0, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  have hcur0 := (hok hoom0).2.2.1 hhr0
  have hstkPos : 0 < st.stkCap := by omega
  have hbsLen : (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail).length = st.stkCap := by
    rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]; omega
  refine wp_fwd_join fun Jm hJm => ?_; fsimp [wpe]; by_cases ho0 : out = 0#64
  · refine jnz_p ho0 (hJm _ m1 (hJ { st with res := out, oom := 1#32, H := H1 } m1
      (by dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr0]; simp)
      ⟨hPin1, by rw [ite_eq_left ho0] at hSt1; exact hSt1, hstk0, hstkCraw, hstkNone, hbase,
        hcbWf1, hcbKeys0, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen,
        Or.inr rfl, hstLe, fun h => by cases h⟩
      hm1 rfl rfl rfl rfl))
  · obtain ⟨rE, houtL, houtRel⟩ := hout ho0; rw [ite_eq_right ho0] at hSt1
    refine jnz_np ho0 (wp_join_state0 (α := LkHeapMap × AllocMap × LkRepCacheBuf craw)
      (fun a m2 => let (H2, ext2, cb2) := a
        LkHeapPin H0 H2 ∧
        LkAlgHeapInvLe M H2 (linstTotalRcP R cb2 st.frames 0#32 1#32 out) ∧
        cacheBaseExtD craw cb2 ext2 = (ext0.insert craw crawCap).insert st.stk st.stkCap ∧
        v2RepCacheWfOn cb2 ext2 H2 (v2ExprInstRel lps lvs) ∧
        (∀ ent ∈ cb2.slots, ent.key ≠ 0#64 → ∃ e, LiveExprIn H0 ent.key e) ∧
        v2LInstFramesOk H0 H2 lps lvs e0 st.frames st.topE ∧
        LiveExprIn H2 out rE ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆
          (region (craw + 408#64) (crawCap - 408) ⋆ F)) m2)
      (fun _ ⟨H2, ext2, cb2⟩ m2 ⟨hP2, hS2, hb2, hc2, hk2, hfr2, ho2, hm2⟩ =>
        hJm _ m2 (hJ { st with hasRes := 1#32, res := out, H := H2, ext := ext2, cb := cb2 } m2
          (by dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr0]
              have := lkExprInstLPWorkP_ge2 st.topE; simp; omega)
          ⟨hP2, by rw [hoom0]; exact hS2, hstk0, hstkCraw, hstkNone, hb2, hc2, hk2, hflen, htopLe,
            hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, Or.inl hoom0, hstLe,
            fun _ => ⟨Or.inr rfl, hfr2, (fun h => by cases h), fun _ => ⟨rE, ho2, houtRel⟩⟩⟩
          hm2 rfl rfl rfl rfl))
      fun Jc hJc => ?_)
    have hcur1 : LiveExprIn H1 st.cur st.topE := liveExprIn_mono hPin1.1 hcur0
    refine wpCall env.hUnsh <| lkAlgRc_is_likely_unshared hcur1
      (by unfold LkLInstLoopMemP at hm1; fperm hm1)
      fun b hb => ?_; fsimp [wpe]
    rcases hb with rfl | rfl
    · refine jnz_p rfl ?_
      have hcExt : st.ext craw ≠ none := by
        rw [cacheBaseExtD_craw_some_p hstkCraw hbase]; simp
      have hStIns : LkAlgHeapInvLe M H1 (fun q => (R q + linstStackRcP st.frames q + rcUnit out q) +
          lkRepSlotRc st.cb.slots q) := by
        have hEq : linstTotalRcP R st.cb st.frames 0#32 1#32 out =
            (fun q => (R q + linstStackRcP st.frames q + rcUnit out q) +
              lkRepSlotRc st.cb.slots q) := by
          funext q; simp only [linstTotalRcP, and_self, ↓reduceIte]; omega
        exact hEq ▸ hSt1
      exact wpCall env.hRepIns <| by
        dsimp only [vals, Arg.val]
        exact v2RepCacheBuf_le_insert
          (F := bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆
            (region (craw + 408#64) (crawCap - 408) ⋆ F)) hcExt
          (fun hne => by
            have h := lkExtFramed_linst_erase_cb hFr0 hstkPos hbsLen hne hbase
            intro p c hp m2 hm2; exact h p c hp m2 (by fperm hm2))
          hStIns hcbWf1 hcur1 houtL houtRel (by unfold LkLInstLoopMemP at hm1; fperm hm1)
          fun _ H2 ext2 cb2 m2 hPin12 hExt2 hcb2 hk2 hSt2 hm2 =>
            hJc (H2, ext2, cb2) m2 ⟨lkHeapPin_trans hPin1 hPin12,
              by
                have hEq : (fun q => (R q + linstStackRcP st.frames q + rcUnit out q) +
                    lkRepSlotRc cb2.slots q) = linstTotalRcP R cb2 st.frames 0#32 1#32 out := by
                  funext q; simp only [linstTotalRcP, and_self, ↓reduceIte]; omega
                exact hEq ▸ hSt2,
              (cacheBaseExtD_ins_pres_p hExt2).trans hbase, hcb2,
              fun ent he hk => by
                rcases hk2 ent he hk with ⟨e', he', heq⟩ | heq
                · rw [← heq]; exact hcbKeys0 e' he' (heq ▸ hk)
                · exact ⟨st.topE, heq ▸ hcur0⟩,
              v2LInstFramesOk_mono hPin12.1 hfrs1, liveExprIn_mono hPin12.1 houtL, by fperm hm2⟩
    · exact jnz_np (by decide) (hJc (H1, st.ext, st.cb) m1
        ⟨hPin1, hSt1, hbase, hcbWf1, hcbKeys0, hfrs1, houtL, hm1⟩)

private theorem linst_leaf_same_pin_wp {Γ : Env} {M : Nat} {rt craw ptr : BitVec 64}
    {H0 H1 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {st : LkLInstLoopStP craw} {m1 : Mem 64}
    {J : Cont [i32, i64, i32]}
    (env : EnvP Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hPin1 : LkHeapPin H0 H1) (hcbWf1 : v2RepCacheWfOn st.cb st.ext H1 (v2ExprInstRel lps lvs))
    (hfrs1 : v2LInstFramesOk H0 H1 lps lvs e0 st.frames st.topE)
    (hSt1 : LkAlgHeapInvLe M H1 (rcAdd1 (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) ptr))
    (hself : v2ExprInstRel lps lvs st.topE st.topE)
    (hm1 : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F)
      { st with H := H1 } m1)
    (hJ : ∀ (st' : LkLInstLoopStP craw) m', st'.meas < st.meas →
      LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st' →
      LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st' m' →
      st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
      J (st'.hasRes, st'.res, st'.oom, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ptr, ()) fun _ =>
      .call "lk_inc" (as := [i64]) (bs := []) (.var st.cur, ()) fun _ =>
      .jump J (.imm 1, .var st.cur, .var st.oom, ())) m1 := by
  rcases hinv with ⟨_, _, hstk0, hstkCraw, hstkNone, hbase, _, hcbKeys0, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  have hcur0 := (hok hoom0).2.2.1 hhr0
  have hstkPos : 0 < st.stkCap := by omega
  have hbsLen : (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail).length = st.stkCap := by
    rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]; omega
  have hFr1 := v2ExtFramed_dfs_full hFr0 hstkPos hbsLen hstkCraw hbase hcbWf1
  refine wpCall env.hDec <| lkAlgLe_dec_pin hFr1 hPinBase hPin1
    (fun q => by dsimp only [linstTotalRcP]; omega) hSt1
    (by unfold LkLInstLoopMemP at hm1; fperm hm1)
    fun _ H2 m2 hPin2 hle12 _ hSt2 hm2 => ?_
  have hcur2 : LiveExprIn H2 st.cur st.topE := liveExprIn_mono hPin2.1 hcur0
  have hcb2 := v2RepCacheWfOn_mono_pin hSt1.1 hPin1 hPin2
    (R := fun q => R q + linstStackRcP st.frames q)
    (hle12.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [linstTotalRcP] at hq ⊢; omega)) hcbKeys0 hcbWf1
  have hfrs2 := v2LInstFramesOk_mono_on (Rbase := fun q => R q + lkRepSlotRc st.cb.slots q)
    (hle12.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [linstTotalRcP] at hq ⊢; omega)) hfrs1
  exact wpCall env.hInc <| lkAlgLe_inc hSt2 (liveExprIn_liveObjAtH hcur2) hm2
    fun m3 hle23 hSt3 hm3 =>
      hJ { st with hasRes := 1#32, res := st.cur, H := H2.incAtN st.cur 1 } m3
        (by dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr0]
            have := lkExprInstLPWorkP_ge2 st.topE; simp; omega)
        ⟨lkHeapPin_incAtN st.cur hPin2,
         by
           have hEq : rcAdd1 (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) st.cur =
               linstTotalRcP R st.cb st.frames st.oom 1#32 st.cur := by
             funext q; simp only [linstTotalRcP, hoom0, rcAdd1, rcUnit]
             by_cases h : q = st.cur <;> simp [h] <;> omega
           exact hEq ▸ hSt3,
         hstk0, hstkCraw, hstkNone, hbase, v2RepCacheWfOn_mono_ext hle23 (fun _ => rfl) hcb2,
         hcbKeys0, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen,
         Or.inl hoom0, hstLe,
         fun _ => ⟨Or.inr rfl, v2LInstFramesOk_mono hle23 hfrs2, (fun h => by cases h),
           fun _ => ⟨st.topE, liveExprIn_mono hle23 hcur2, hself⟩⟩⟩
        (by unfold LkLInstLoopMemP; dsimp only; fperm hm3) rfl rfl rfl rfl

private theorem linst_descent_push_pin_wp {Γ : Env} {M : Nat}
    {rt pool e0p psp vsp craw sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {B L Jc Jd3 Jd4 : Cont LInstLoopTsP} {st : LkLInstLoopStP craw} {m : Mem 64}
    (env : EnvP Γ)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hcomp : match st.topE with
      | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ =>
        True | _ => False)
    (hm : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hL : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st L)
    (hJd4 : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jd4) :
    wp Γ Q X (linstDescentTagExprP rt pool e0p psp vsp craw sraw B L Jc Jd3
      (lkExprTagP st.topE) st.proj |> kJnzED |> kGrpED Jd4 |> kFD) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvFull := hinv
  rcases hinv with ⟨hPin, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys0, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; have hcur0 := hhr0Ok hhr0
  simp only [linstDescentTagExprP, linstDescentExprP, linstIterExprP, linstLoopRootP, kFD, kL0D,
    kLetD, kCallD, kJnzTD, kJnzED, kGrpB0D, kGrpED, lk_expr_instantiate_lparams_body, Blocks.get,
    LkLInstLoopStP.proj, ↓reduceDIte]
  refine wp_join_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × AllocMap × Nat × List UInt8) (fun a => (a.1, a.2.1, 0#32, ()))
    (fun a m1 => let (cap', stk', ext', stkCap', tl') := a
      stk' ≠ 0#64 ∧ stk' ≠ craw ∧ ext0 stk' = none ∧
      cacheBaseExtD craw st.cb ext' = (ext0.insert craw crawCap).insert stk' stkCap' ∧
      v2RepCacheWfOn st.cb ext' st.H (v2ExprInstRel lps lvs) ∧ st.top.toNat < cap'.toNat ∧
      0 < cap'.toNat ∧ cap'.toNat ≤ 0x01000000 ∧ 32 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧
      stk'.toNat + stkCap' < 2 ^ 64 ∧ 32 * st.frames.length + tl'.length = stkCap' ∧
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆ st.cb.mem ⋆
        bytes stk' (bytes64 (linstFramesWordsP st.frames.reverse) ++ tl') ⋆ F1) m1) ?_ ?_
  · rintro _Jr ⟨cap', stk', ext', stkCap', tl'⟩ m1
      ⟨hstk0', hstkCraw', hstkNone', hbase', hcbWf', htopLt', hcapPos', hcapLe',
       hstkCapLe', hstkCapLt', hstkFit', htotLen', hm1⟩
    dsimp only [Blocks.get]; let frNew : LkLInstFrameP := ⟨st.topE, st.cur, 0, 0#64, 0#64⟩
    fsimp [wpe]
    refine stk4_push_frame_p frNew (top := st.top) (tail := tl') hflen (by omega)
      (by omega)
      (by fperm hm1 : (bytes stk' _ ⋆ (LkTwoZoneExtInv rt st.H _ ext' ⋆ st.cb.mem ⋆ F1)) m1)
      fun m5 hm5 => ?_
    have hm5_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆ (st.cb.mem ⋆
        bytes stk' (bytes64 (linstFramesWordsP (frNew :: st.frames).reverse) ++ tl'.drop 32) ⋆ F1))
        m5 := by fperm hm5
    have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hfin : ∀ (ch : LkExpr) (chp : BitVec 64), LiveExprIn H0 chp ch →
        v2LInstFrameStWf st.H lps lvs frNew → frNew.expectChild = ch →
        lkExprInstLPFrameWorkP st.topE 0 + lkExprInstLPWorkP ch < lkExprInstLPWorkP st.topE →
        Jd4 (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ()) m5 := by
      intro ch chp hch0 hstWf' hexp' hwk
      let stN : LkLInstLoopStP craw := ⟨cap', stk', st.top + 1#64, chp, 0#32, st.res, 0#32,
        st.H, ext', st.cb, stkCap', frNew :: st.frames, tl'.drop 32, ch⟩
      have hRcEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
          linstTotalRcP R st.cb (frNew :: st.frames) 0#32 0#32 st.res := by
        funext q; simp [linstTotalRcP, linstStackRcP, frNew, LkLInstFrameP.rc, hoom0, hhr0]
      rw [hhr0]; refine hJd4 stN m5 ?_ ?_ (by unfold LkLInstLoopMemP; dsimp only [stN]; fperm hm5)
      · simp only [stN, LkLInstLoopStP.meas, List.map_cons, lkExprInstLPStackWorkP, frNew]
        rw [hoom0, hhr0]; simp only [↓reduceIte]; omega
      · exact ⟨hPin, hRcEq ▸ hSt, hstk0', hstkCraw', hstkNone', hbase', hcbWf', hcbKeys0,
          by simp [stN, htop1, hflen], by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe',
          hstkCapLe', hstkCapLt', hstkFit',
          by simp only [stN, List.length_cons, List.length_drop]; omega,
          Or.inl rfl, fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · dsimp [frNew]; omega
            · exact hstLe f h,
          fun _ =>
            ⟨Or.inl rfl, ⟨⟨hcur0, hstWf'⟩, hexp', hfrs⟩, fun _ => hch0, (fun h => by cases h)⟩⟩
    refine wp_fwd_join fun Jch hJch => ?_; cases he : st.topE with
    | app fn arg =>
      rw [he] at hcur0; rcases hcur0 with ⟨fp, _, hc0, hf0, _⟩
      dsimp only [lkExprTagP]; fsimp [wpe]; refine jnz_p rfl ?_
      exact wpCall env.hGet <| liveCtor_get_spec_le hSt (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono
        hc0)
        hm5_w (by simp) (hJch (fp, ()) m5 (hfin fn fp hf0 (by simp [frNew, v2LInstFrameStWf, he])
          (by simp [frNew, LkLInstFrameP.expectChild, he])
          (by rw [he]; simp [lkExprInstLPFrameWorkP, lkExprInstLPWorkP]; omega)))
    | lam _ ty b _ | forallE _ ty b _ | letE _ ty val b _ =>
      rw [he] at hcur0; dsimp only [lkExprTagP]; fsimp [wpe]; refine jnz_np (by decide) ?_
      refine wp_fwd_join fun Jc2 hJc2 => wp_join_state0 (α := Unit) (fun _ ml => m5 = ml)
        (fun _ _ _ hmEq => by
          subst hmEq
          first
          | (rcases hcur0 with ⟨_, tp, _, hc0, _, ht0, _⟩
             exact wpCall env.hGet <| liveCtor_get_spec_le hSt
               (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm5_w (by simp)
               (hJc2 (tp, ()) m5 (hJch (tp, ()) m5 (hfin ty tp ht0
                 (by simp [frNew, v2LInstFrameStWf, he])
                 (by simp [frNew, LkLInstFrameP.expectChild, he])
                 (by rw [he]; simp [lkExprInstLPFrameWorkP, lkExprInstLPWorkP]; omega)))))
          | (rcases hcur0 with ⟨_, tp, _, _, hc0, _, ht0, _, _⟩
             exact wpCall env.hGet <| liveCtor_get_spec_le hSt
               (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm5_w (by simp)
               (hJc2 (tp, ()) m5 (hJch (tp, ()) m5 (hfin ty tp ht0
                 (by simp [frNew, v2LInstFrameStWf, he])
                 (by simp [frNew, LkLInstFrameP.expectChild, he])
                 (by rw [he]; simp [lkExprInstLPFrameWorkP, lkExprInstLPWorkP]; omega))))))
        fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m5 rfl
    | mdata _ e' | proj _ _ e' =>
      rw [he] at hcur0; dsimp only [lkExprTagP]; fsimp [wpe]; refine jnz_np (by decide) ?_
      refine wp_fwd_join fun Jc2 hJc2 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_fwd_join fun Jc3 hJc3 => ?_; fsimp [wpe]
          first
          | (rcases hcur0 with ⟨_, ep', hc0, _, he0'⟩
             exact jnz_p rfl (wpCall env.hGet <| liveCtor_get_spec_le hSt
               (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm5_w (by simp)
               (hJc3 (ep', ()) m5 (hJc2 (ep', ()) m5 (hJch (ep', ()) m5
                 (hfin e' ep' he0' (by simp [frNew, v2LInstFrameStWf, he])
                   (by simp [frNew, LkLInstFrameP.expectChild, he])
                   (by rw [he]; simp [lkExprInstLPFrameWorkP, lkExprInstLPWorkP])))))))
          | (rcases hcur0 with ⟨_, _, ep', hc0, _, _, he0'⟩
             exact jnz_np (by decide) (wpCall env.hGet <| liveCtor_get_spec_le hSt
               (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm5_w (by simp)
               (hJc3 (ep', ()) m5 (hJc2 (ep', ()) m5 (hJch (ep', ()) m5
                 (hfin e' ep' he0' (by simp [frNew, v2LInstFrameStWf, he])
                   (by simp [frNew, LkLInstFrameP.expectChild, he])
                   (by rw [he]; simp [lkExprInstLPFrameWorkP, lkExprInstLPWorkP])))))))
    | _ => rw [he] at hcomp; exact False.elim hcomp
  · intro Jr hJr; fsimp [wpe]; by_cases hfull : st.top = st.cap
    · refine jnz_p hfull ?_
      obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk4_realloc_p hcapPos hcapLe
      have hoomStep : ∀ m1, (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
          bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆ F1) m1 →
          L { st with oom := 1#32 }.proj m1 := fun m1 hm1 =>
        hL { st with oom := 1#32 } m1
          (by dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr0]; simp)
          ⟨hPin, by
            have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
                linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res := by
              funext q; simp [linstTotalRcP, hoom0, hhr0]
            exact hEq ▸ hSt,
            hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys0, hflen, htopLe, hcapPos, hcapLe,
            hstkCapLe, hstkCapLt, hstkFit, htotLen, Or.inr rfl, hstLe, fun h => by cases h⟩ hm1
      refine jnz_f huleF ?_
      by_cases hbig : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = true
      · exact jnz_t hbig (hoomStep m hm)
      · have hsm := Bool.eq_false_iff.mpr hbig
        have hncapLe : (st.cap <<< (1 : BitVec 64)).toNat ≤ 0x01000000 := by
          unfold BitVec.ult at hsm; simp at hsm; omega
        refine jnz_f hsm ?_
        obtain ⟨hstkSome, _⟩ := cacheBaseExtD_stk_some_p hstkCraw hbase
        have hbsLen : (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail).length =
            st.stkCap := by
          rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]
          omega
        have hExtEq : st.ext = (st.ext.erase st.stk).insert st.stk st.stkCap := by
          funext q; by_cases hq : q = st.stk
          · subst hq; simp [AllocMap.insert, hstkSome]
          · simp [AllocMap.insert, AllocMap.erase, hq]
        refine wpCall env.hRealloc <| by
          dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_realloc_buf (extRest := st.ext.erase st.stk)
            hstk0 hnszNe (by omega) hbsLen (AllocMap.erase_self _ _)
            (by rw [← hExtEq]; unfold LkLInstLoopMemP at hm; fperm hm) fun np m1 hresR => ?_
          rcases hresR with ⟨rfl, hm1⟩ | ⟨newCap, bs', hnp0, hnewLe, _, _, hnpFit,
            hnpNone, hbs'Len, hpre', hm1⟩
          · fsimp [wpe]; exact jnz_p rfl (hoomStep m1 (by rw [← hExtEq] at hm1; fperm hm1))
          · fsimp [wpe]; refine jnz_np hnp0 ?_
            obtain ⟨hnpCraw, hnpExt0, hcbPres', hbase'⟩ :=
              v2CacheBaseExtD_realloc_stk (newCap := newCap) hstkCraw hstkNone hcbWf hbase hnpNone
            have hwsLen : (linstFramesWordsP st.frames.reverse).length = 4 * st.frames.length := by
              rw [linstFramesWordsP_length, List.length_reverse]
            rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
              rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat
              rw [hnsz]; omega)] at hm1
            have hnewLe' : 32 * (2 * st.cap.toNat) ≤ newCap := by
              change ((st.cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat ≤ newCap at hnewLe
              rwa [hnsz] at hnewLe
            rw [hoom0]
            exact hJr (st.cap <<< (1 : BitVec 64), np, (st.ext.erase st.stk).insert np newCap,
                newCap, bs'.drop (8 * (linstFramesWordsP st.frames.reverse).length)) m1
              ⟨hnp0, hnpCraw, hnpExt0, hbase',
                v2RepCacheWfOn_mono_ext (LkHeapLe.refl st.H) hcbPres' hcbWf,
                by rw [hncap]; omega, by rw [hncap]; omega, hncapLe, by rw [hncap]; exact hnewLe',
                by omega, hnpFit, by rw [List.length_drop, hbs'Len, hwsLen]; omega, by fperm hm1⟩
    · refine jnz_np hfull ?_; rw [hoom0]
      exact hJr (st.cap, st.stk, st.ext, st.stkCap, st.tail) m
        ⟨hstk0, hstkCraw, hstkNone, hbase, hcbWf,
          by have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm⟩

private theorem linstFramesOkP_topE_nb {H0 H : LkHeapMap} {lps : List LkName} {lvs : List LkLevel}
    {e0 : LkExpr} (he0Nb : LkExprNatsBound e0) :
    ∀ {frames : List LkLInstFrameP} {topE : LkExpr},
      v2LInstFramesOk H0 H lps lvs e0 frames topE → LkExprNatsBound topE
  | [], _, h => h ▸ he0Nb
  | fr :: rest, topE, ⟨⟨_, hstWf⟩, hexp, hrest⟩ => by
    have hfrNb : LkExprNatsBound fr.orig := linstFramesOkP_topE_nb he0Nb hrest
    dsimp only [v2LInstFrameStWf, LkLInstFrameP.expectChild] at hstWf hexp
    cases ho : fr.orig with
    | app f a =>
      rw [ho] at hstWf hexp hfrNb; dsimp only at hexp
      split at hexp <;> (rw [← hexp]; first | exact hfrNb.1 | exact hfrNb.2)
    | lam _ t b _ | forallE _ t b _ =>
      rw [ho] at hstWf hexp hfrNb; dsimp only at hexp
      split at hexp <;> (rw [← hexp]; first | exact hfrNb.2.1 | exact hfrNb.2.2)
    | letE _ t v b _ =>
      rw [ho] at hstWf hexp hfrNb; dsimp only at hexp
      split at hexp
      · rw [← hexp]; exact hfrNb.2.1
      · split at hexp <;> (rw [← hexp]; first | exact hfrNb.2.2.1 | exact hfrNb.2.2.2)
    | mdata _ ch => rw [ho] at hexp hfrNb; dsimp only at hexp; rw [← hexp]; exact hfrNb
    | proj _ _ ch => rw [ho] at hexp hfrNb; dsimp only at hexp; rw [← hexp]; exact hfrNb.2.2
    | _ => rw [ho] at hstWf; exact False.elim hstWf

public section

/-- Full descent WP for `lk_expr_instantiate_lparams_pin_le_wp`: short-circuit, cache lookup,
`.sort`, `.const`, and compound 4-word push/realloc. -/
theorem lk_linst_descent_pin_le_wp {Γ : Env} {M : Nat}
    {rt pool e0p psp vsp craw sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {B L Jc : Cont LInstLoopTsP}
    {st : LkLInstLoopStP craw} {m : Mem 64}
    (envL : LkLInstPinLeEnv Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hlvDb : ∀ v ∈ lvs, v.DepthBounded)
    (he0Nb : LkExprNatsBound e0) (hlpsNb : ∀ nm ∈ lps, LkNameNatsBound nm)
    (hlvNb : ∀ v ∈ lvs, LkLevelNatsBound v)
    (hps0 : LiveLpsIn H0 psp lps) (hvs0 : LiveLevelsIn H0 vsp lvs)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hm : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hL : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st L)
    (hJc : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jc) :
    wp Γ Q X (linstDescentExprP rt pool e0p psp vsp craw sraw B L Jc st.proj) m := by
  have env := envP_of_le envL
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvFull := hinv
  rcases hinv with ⟨hPin, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys0, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0
  have hcur0 := hhr0Ok hhr0; have hcurH := liveExprIn_mono hPin.1 hcur0
  have hstkPos : 0 < st.stkCap := by omega
  have hbsLen : (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail).length = st.stkCap := by
    rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]; omega
  have hFrSt := v2ExtFramed_dfs_full hFr0 hstkPos hbsLen hstkCraw hbase hcbWf
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆ F1))
      m := by unfold LkLInstLoopMemP at hm; fperm hm
  simp only [linstDescentExprP, linstIterExprP, linstLoopRootP, kFD, kL0D, kLetD, kCallD, kJnzTD,
    kJnzED, kGrpB0D, kGrpED, lk_expr_instantiate_lparams_body, Blocks.get, LkLInstLoopStP.proj,
    ↓reduceDIte]
  refine wp_fwd_join fun Jd hJd => ?_
  have hJd' : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs F1 st Jd :=
    fun st' m' hmt hi' hm' => hJd _ m' (hJc st' m' hmt hi' hm')
  refine wpCall env.hHasLP <| lkAlgLe_expr_has_level_param hSt hcurH
    (liveExprIn_bVarRangeBounded hcurH) hm_w ?_; fsimp [wpe]
  cases hlp : st.topE.structHasLevelParam
  · refine jnz_p rfl (linst_inc_res_pin_wp env hinvFull hoom0 hhr0
      ⟨st.topE, hcurH, v2ExprInstRel_self st.topE (Or.inl hlp)⟩ hm_w hJd')
  · refine jnz_np (by decide) (wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun hit m1 => m = m1 ∧
        (hit = 0#64 ∨ (hit ≠ 0#64 ∧ ∃ rE, LiveExprIn st.H hit rE ∧
          v2ExprInstRel lps lvs st.topE rE)))
      ?_ ?_)
    · rintro _Jh hit _ ⟨rfl, hhit⟩
      refine wp_fwd_join fun Jd2 hJd2 => ?_; fsimp [wpe]; by_cases hhit0 : hit = 0#64
      · refine jnz_ne_f hhit0 (wpCall env.hTag <| liveExpr_objTag_spec_le hSt hcurH hm_w
          (wp_fwd_join fun Jd3 hJd3 => ?_))
        have hJd3' : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs F1 st Jd3 :=
          fun st' m' hmt hi' hm' => hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm'))
        have htagCases :
            (∃ u, st.topE = .sort u ∧ lkExprTagP st.topE = 3#32) ∨
            (∃ nm us, st.topE = .const nm us ∧ lkExprTagP st.topE = 4#32) ∨
            (lkExprTagP st.topE ≠ 3#32 ∧ lkExprTagP st.topE ≠ 4#32 ∧
              match st.topE with
              | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
              | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
          cases he : st.topE <;> rw [he] at hlp
          all_goals first
            | (simp [LkExpr.structHasLevelParam] at hlp; done)
            | exact Or.inl ⟨_, rfl, rfl⟩
            | exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
            | exact Or.inr (Or.inr ⟨by dsimp [lkExprTagP]; decide, by dsimp [lkExprTagP]; decide,
                trivial⟩)
        apply FC.Head.head_wp_cmp_eq rfl rfl
        rcases htagCases with ⟨u, he, htag3⟩ | ⟨nm, us, he, htag4⟩ | ⟨hne3, hne4, hcomp⟩
        · refine jnz_t (beq_iff_eq.mpr htag3) ?_
          rw [he] at hcurH; rcases hcurH with ⟨up, hcS, hupH, hupDb⟩
          refine wpCall env.hGet <| liveCtor_get_spec_le hSt hcS hm_w (by simp) ?_
          apply wp_call_of_spec; apply env.hLvlInst; dsimp only [vals, Arg.val]
          have huNb : LkLevelNatsBound u := by
            have := linstFramesOkP_topE_nb he0Nb hfrs; rw [he] at this; exact this
          refine ⟨M, st.H,
            linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res, st.ext,
            st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆
              region (craw + 408#64) (crawCap - 408) ⋆ F, u, lps, lvs,
            hFrSt, hSt, hupH, liveLpsIn_mono hPin.1 hps0, liveLevelsIn_mono hPin.1 hvs0,
            hupDb, hlvDb, huNb, hlpsNb, hlvNb, by dsimp only [F1] at hm_w; fperm hm_w,
            fun nu H1 m1 hPin01 hSt1 hm1 hnu => ?_⟩
          have hPin1 := lkHeapPin_trans hPin hPin01
          have hcb1 := v2RepCacheWfOn_mono_ext hPin01.1 (fun _ => rfl) hcbWf
          have hfrs1 := v2LInstFramesOk_mono hPin01.1 hfrs
          refine wp_fwd_join fun Js1 hJs1 => ?_; fsimp [wpe]
          by_cases hnu0 : nu = 0#64
          · subst hnu0; refine jnz_p rfl (hJs1 _ m1 (hJd3' { st with oom := 1#32, H := H1 } m1
              (by dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr0]; simp)
              ⟨hPin1, by
                have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
                    linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res := by
                  funext q; simp [linstTotalRcP, hoom0, hhr0]
                simpa [hEq] using hSt1,
                hstk0, hstkCraw, hstkNone, hbase, hcb1, hcbKeys0, hflen, htopLe, hcapPos, hcapLe,
                hstkCapLe, hstkCapLt, hstkFit, htotLen, Or.inr rfl, hstLe, fun h => by cases h⟩
              (by unfold LkLInstLoopMemP; dsimp only; fperm hm1)))
          · obtain ⟨rL, hnuL, hnuRel, hnuDb⟩ := hnu hnu0; rw [ite_eq_right hnu0] at hSt1
            refine jnz_np hnu0 (wp_fwd_join fun Js2 hJs2 => ?_); fsimp [wpe]
            have hJleaf : ∀ st' m', st'.meas < st.meas →
                LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st' →
                LkLInstLoopMemP rt F1 st' m' →
                st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
                Js2 (st'.hasRes, st'.res, st'.oom, ()) m' := fun st' m' hmt hi' hm' hc hs ht hcu =>
              hJs2 _ m' (hJs1 _ m'
                (by rw [← hc, ← hs, ← ht, ← hcu]; exact hJd3' st' m' hmt hi' hm'))
            have hSt1' : LkAlgHeapInvLe M H1
                (rcAdd1 (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) nu) := by
              rw [hoom0, hhr0] at hSt1; exact hSt1
            by_cases hsame : nu = up
            · refine jnz_p hsame (linst_leaf_same_pin_wp env hFr0 hPinBase hinvFull hoom0 hhr0
                hPin1 hcb1 hfrs1 hSt1'
                (by have hEqU : rL = u :=
                      liveLevelIn_func hSt1'.1 hnuL (hsame ▸ liveLevelIn_mono hPin01.1 hupH)
                    rw [he]; exact ⟨u, hEqU ▸ hnuRel, rfl⟩)
                (by unfold LkLInstLoopMemP; dsimp only; fperm hm1) hJleaf)
            · refine jnz_np hsame (wpCall env.hMkSort <| lkAlgLe_expr_mk_sort_pin
                (v2ExtFramed_dfs_full hFr0 hstkPos hbsLen hstkCraw hbase hcb1) hPinBase hPin1
                (fun q => by dsimp only [linstTotalRcP]; omega) hSt1' hnuL hnuDb hm1
                fun out H2 m2 hPin2 hle12 hSt2 hm2 hout => ?_)
              have hcb2 := v2RepCacheWfOn_mono_pin hSt1'.1 hPin1 hPin2
                (R := fun q => R q + linstStackRcP st.frames q)
                (hle12.anti (heapReach_mono_root fun q hq => by
                  unfold rcSupp at hq ⊢; dsimp only [linstTotalRcP] at hq ⊢; omega)) hcbKeys0 hcb1
              have hfrs2 := v2LInstFramesOk_mono_on
                (Rbase := fun q => R q + lkRepSlotRc st.cb.slots q)
                (hle12.anti (heapReach_mono_root fun q hq => by
                  unfold rcSupp at hq ⊢; dsimp only [linstTotalRcP] at hq ⊢; omega)) hfrs1
              have hSt2' : LkAlgHeapInvLe M H2 (if out = 0#64 then
                  linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res
                else linstTotalRcP R st.cb st.frames 0#32 1#32 out) := by
                have hEq : (if out = 0#64 then linstTotalRcP R st.cb st.frames 0#32 0#32 st.res
                    else rcAdd1 (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) out) =
                    (if out = 0#64 then linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res
                    else linstTotalRcP R st.cb st.frames 0#32 1#32 out) := by
                  funext q; by_cases ho : out = 0#64 <;>
                    simp only [ho, ↓reduceIte, linstTotalRcP, hhr0, rcAdd1, rcUnit]
                  · simp
                  · by_cases hq : q = out <;> simp [hq] <;> omega
                exact hEq ▸ hSt2
              exact linst_leaf_post_mk_pin_wp env hFr0 hinvFull hoom0 hhr0 hPin2 hcb2 hfrs2 hSt2'
                (fun ho => ⟨.sort rL, (hout ho).2, by rw [he]; exact ⟨rL, hnuRel, rfl⟩⟩)
                (by unfold LkLInstLoopMemP; dsimp only; fperm hm2) hJleaf
        · refine jnz_f (by rw [htag4]; decide) (wp_fwd_join fun Jd4 hJd4 => ?_)
          have hJd4' : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs F1 st Jd4 :=
            fun st' m' hmt hi' hm' => hJd4 _ m' (hJd3' st' m' hmt hi' hm')
          apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_t (beq_iff_eq.mpr htag4) ?_
          rw [he] at hcurH; rcases hcurH with ⟨nmp, usp, hcC, hnmH, huspH, huspDb⟩
          refine wpCall env.hGet <| liveCtor_get_spec_le hSt hcC hm_w (by simp) ?_
          apply wp_call_of_spec; apply env.hLvlListInst; dsimp only [vals, Arg.val]
          have husNb : ∀ u ∈ us, LkLevelNatsBound u := by
            have := linstFramesOkP_topE_nb he0Nb hfrs; rw [he] at this; exact this.2
          refine ⟨M, st.H,
            linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res, st.ext,
            st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWordsP st.frames.reverse) ++ st.tail) ⋆
              region (craw + 408#64) (crawCap - 408) ⋆ F, us, lps, lvs,
            hFrSt, hSt, huspH, liveLpsIn_mono hPin.1 hps0, liveLevelsIn_mono hPin.1 hvs0,
            fun u hu => ⟨huspDb u hu, husNb u hu⟩, hlpsNb,
            fun v hv => ⟨hlvDb v hv, hlvNb v hv⟩, by dsimp only [F1] at hm_w; fperm hm_w,
            fun nus H1 m1 hPin01 hSt1 hm1 hnus => ?_⟩
          have hPin1 := lkHeapPin_trans hPin hPin01
          have hcb1 := v2RepCacheWfOn_mono_ext hPin01.1 (fun _ => rfl) hcbWf
          have hfrs1 := v2LInstFramesOk_mono hPin01.1 hfrs
          refine wp_fwd_join fun Jc1 hJc1 => ?_; fsimp [wpe]
          by_cases hnus0 : nus = 0#64
          · subst hnus0; refine jnz_p rfl (hJc1 _ m1 (hJd4' { st with oom := 1#32, H := H1 } m1
              (by dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr0]; simp)
              ⟨hPin1, by
                have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
                    linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res := by
                  funext q; simp [linstTotalRcP, hoom0, hhr0]
                simpa [hEq] using hSt1,
                hstk0, hstkCraw, hstkNone, hbase, hcb1, hcbKeys0, hflen, htopLe, hcapPos, hcapLe,
                hstkCapLe, hstkCapLt, hstkFit, htotLen, Or.inr rfl, hstLe, fun h => by cases h⟩
              (by unfold LkLInstLoopMemP; dsimp only; fperm hm1)))
          · obtain ⟨rLs, hnusL, hnusRel, hnusDb⟩ := hnus hnus0; rw [ite_eq_right hnus0] at hSt1
            refine jnz_np hnus0 (wp_fwd_join fun Jc2 hJc2 => ?_); fsimp [wpe]
            have hJleaf : ∀ st' m', st'.meas < st.meas →
                LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st' →
                LkLInstLoopMemP rt F1 st' m' →
                st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
                Jc2 (st'.hasRes, st'.res, st'.oom, ()) m' := fun st' m' hmt hi' hm' hc hs ht hcu =>
              hJc2 _ m' (hJc1 _ m'
                (by rw [← hc, ← hs, ← ht, ← hcu]; exact hJd4' st' m' hmt hi' hm'))
            have hSt1' : LkAlgHeapInvLe M H1
                (rcAdd1 (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) nus) := by
              rw [hoom0, hhr0] at hSt1; exact hSt1
            by_cases hsame : nus = usp
            · refine jnz_p hsame (linst_leaf_same_pin_wp env hFr0 hPinBase hinvFull hoom0 hhr0
                hPin1 hcb1 hfrs1 hSt1'
                (by have hEqUs : rLs = us :=
                      liveLevelsIn_func hSt1'.1 hnusL (hsame ▸ liveLevelsIn_mono hPin01.1 huspH)
                    rw [he]; exact ⟨us, hEqUs ▸ hnusRel, rfl⟩)
                (by unfold LkLInstLoopMemP; dsimp only; fperm hm1) hJleaf)
            · refine jnz_np hsame ?_
              have hcC1 := lkTwoZoneCtor_mono hPin01.1.to_lkHeapMono hcC
              have hnm1 := liveNameIn_mono hPin01.1 hnmH
              refine wpCall env.hGet <| liveCtor_get_spec_le hSt1' hcC1 hm1 (by simp) ?_
              refine wpCall env.hInc <| lkAlgLe_inc hSt1' (liveName_liveObjAt_p hnm1) hm1
                fun m2 hle12 hSt2 hm2 => ?_
              have hPin2 := lkHeapPin_incAtN nmp hPin1
              have hcb2 := v2RepCacheWfOn_mono_ext hle12 (fun _ => rfl) hcb1
              have hfrs2 := v2LInstFramesOk_mono hle12 hfrs1
              have hSwap : rcAdd1 (rcAdd1
                  (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) nus) nmp =
                  rcAdd1 (rcAdd1 (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) nmp) nus := by
                funext q; simp only [rcAdd1]; omega
              refine wpCall env.hMkConst <| lkAlgLe_expr_mk_const_pin
                (v2ExtFramed_dfs_full hFr0 hstkPos hbsLen hstkCraw hbase hcb2) hPinBase hPin2
                (fun q => by dsimp only [linstTotalRcP]; omega) (hSwap ▸ hSt2)
                (liveNameIn_mono hle12 hnm1) (liveLevelsIn_mono hle12 hnusL) hnusDb hm2
                fun out H3 m3 hPin3 hle23 hSt3 hm3 hout => ?_
              have hcb3 := v2RepCacheWfOn_mono_pin hSt2.1 hPin2 hPin3
                (R := fun q => R q + linstStackRcP st.frames q)
                (hle23.anti (heapReach_mono_root fun q hq => by
                  unfold rcSupp at hq ⊢; dsimp only [linstTotalRcP] at hq ⊢; omega)) hcbKeys0 hcb2
              have hfrs3 := v2LInstFramesOk_mono_on
                (Rbase := fun q => R q + lkRepSlotRc st.cb.slots q)
                (hle23.anti (heapReach_mono_root fun q hq => by
                  unfold rcSupp at hq ⊢; dsimp only [linstTotalRcP] at hq ⊢; omega)) hfrs2
              have hSt3' : LkAlgHeapInvLe M H3 (if out = 0#64 then
                  linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res
                else linstTotalRcP R st.cb st.frames 0#32 1#32 out) := by
                have hEq : (if out = 0#64 then linstTotalRcP R st.cb st.frames 0#32 0#32 st.res
                    else rcAdd1 (linstTotalRcP R st.cb st.frames 0#32 0#32 st.res) out) =
                    (if out = 0#64 then linstTotalRcP R st.cb st.frames 1#32 st.hasRes st.res
                    else linstTotalRcP R st.cb st.frames 0#32 1#32 out) := by
                  funext q; by_cases ho : out = 0#64 <;>
                    simp only [ho, ↓reduceIte, linstTotalRcP, hhr0, rcAdd1, rcUnit]
                  · simp
                  · by_cases hq : q = out <;> simp [hq] <;> omega
                exact hEq ▸ hSt3
              exact linst_leaf_post_mk_pin_wp env hFr0 hinvFull hoom0 hhr0 hPin3 hcb3 hfrs3 hSt3'
                (fun ho => ⟨.const nm rLs, (hout ho).2, by rw [he]; exact ⟨rLs, hnusRel, rfl⟩⟩)
                (by unfold LkLInstLoopMemP; dsimp only; fperm hm3) hJleaf
        · refine jnz_f (beq_false_of_ne hne3) (wp_fwd_join fun Jd4 hJd4 => ?_)
          apply FC.Head.head_wp_cmp_eq rfl rfl
          exact jnz_f (beq_false_of_ne hne4) (linst_descent_push_pin_wp (pool := pool) (e0p := e0p)
            (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3)
            (Jd4 := Jd4) env hinvFull hoom0 hhr0 hcomp hm hL
            fun st' m' hmt hi' hm' => hJd4 _ m' (hJd3' st' m' hmt hi' hm'))
      · refine jnz_ne_t hhit0 (linst_inc_res_pin_wp env hinvFull hoom0 hhr0
          (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr) hm_w
          fun st' m' hmt hi' hm' => hJd2 _ m' (hJd' st' m' hmt hi' hm'))
    · intro Jh hJh
      refine wpCall env.hUnsh <| lkAlgRc_is_likely_unshared hcurH hm_w fun b hb => ?_; fsimp [wpe]
      rcases hb with rfl | rfl
      · exact jnz_p rfl (wpCall env.hRepLk <| v2RepCacheBuf_le_lookup hSt.1 hcbWf hcurH
          (by unfold LkLInstLoopMemP at hm; fperm hm)
          fun r hr => hJh r m ⟨rfl, hr⟩)
      · exact jnz_np (by decide) (hJh 0#64 m ⟨rfl, Or.inl rfl⟩)

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkExprInstantiateLParamsPinLeSpec
#assert_std3 LkLInstPinLeEnv
#assert_std3 v2LInstFrameStWf
#assert_std3 v2LInstFrameWf
#assert_std3 v2LInstFramesOk
#assert_std3 v2LInstFramesOk_mono_on
#assert_std3 v2LInstFramesOk_mono
#assert_std3 v2ExtFramed_dfs_full
#assert_std3 LkLInstLoopInvLe
#assert_std3 LkLInstLoopMemP
#assert_std3 LkLInstBrkInvLe
#assert_std3 LInstContOkLe
#assert_std3 LInstAscContOkLe
#assert_std3 liveExpr_objTag_spec_le
#assert_std3 liveCtor_get_spec_le
#assert_std3 lk_linst_after_loop_pin_le_wp
#assert_std3 lk_linst_descent_pin_le_wp

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyExprBase
