/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real Compiled C0 Inductive Membership, Freeing-Safe `LkIndHeapExtFaithful`, & Phase-1 Bridge
(`SingleFile/UnivAddIndSnapWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E5 `hTc-C` Part-1a foundation:

1. **Real Compiled C0 Membership & Zero-Shadowing (`t_kernel_rfl`):**
   - Verifies that `sfAddIndWrapperFns` (`14` real C0 glue/callback/entry fns) and ALL `108`
     functions of `lkSfIndLayer_fns` belong literally to `lkSfFullMod.fns` and
     `lkSfFullSwarMod.fns`, with `t_kernel_rfl`-checked zero-shadowing disjointness from
     `lkTcFullRecMod.fns`, `sfAssemblyCoreMod.fns`, `lkTcStateLiveCertMod.fns`, and
     `lkSfAdCbSrc_fns` (`0` mocks!).
2. **`LkLiveHeapExtCore`, `lkConcreteHeapDenExt`, & Freeing-Safe `SfMHeapExtFrameOk`:**
   - `LkLiveHeapExtCore rt H` extends `LkLiveHeapInvCore rt H` by owning `lkDelStackMem` inside the
     core so every separated frame `P` and scratch block is disjoint from `rm.delStack`,
     yielding `lkConcreteHeapDenExt rt : LkConcreteHeapDen rt` and `sfMHeapExtFrameOk_real`
     directly from verbatim `c0MheapMallocSpec` and `c0MheapFreeSpec`.
3. **Freeing-Safe `SfTcStateExtFrameOk`, `LkIndHeapExtFaithful`, & Phase-1 Bridge:**
   - Bypasses `UnivArenaDriverWpBase.sfTcStateFrameOk_freeing_obstruction` using
     `SfScratchDisjFromTcState stRaw P kept` and `StPrivOwn stRaw` (instantiated with real compiled
     `lk_tc_state_init` and freeing `lk_tc_state_destroy` in `UnivAddIndSnapWpInit` &
     `UnivAddIndSnapWpDest`).
   - Proves `lkSfAdAddInductiveSpec_phase1_soundB_ext`, `addDeclPayloadB_induct_phase1_ext`,
     `addDeclPayloadCastB_of_induct_phase1_ext`, and
     `lk_env_add_decl_induct_phase1_ext_sound_bounded`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec (LkZoneCoreData lkZoneCore_unpack)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkTcStateLiveCertMod)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase (sfAssemblyCoreMod)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpBase leaked arch imports: {arch.toList}"

/-! ## 1. Real Compiled C0 Membership & Zero-Shadowing (`t_kernel_rfl`) -/

private theorem sfAddIndWrapper_disj_fullRec_bool :
    ((lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns).all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfAddIndWrapper_disj_coreMod_bool :
    ((lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns).all fun f =>
      !(sfAssemblyCoreMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfAddIndWrapper_disj_liveCert_bool :
    ((lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns).all fun f =>
      !(lkTcStateLiveCertMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfAddIndWrapper_disj_ind_bool :
    ((lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns).all fun f =>
      !(lkInd_fns.any fun g => g.name == f.name) &&
      !(lkIndNested_fns.any fun g => g.name == f.name) &&
      !(lkSfAdCbSrc_fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfAddIndLayer3a_disj_fullRec_bool :
    (lkSfIndLayer_fns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name) &&
      !(lkSfAdCbSrc_fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private def sfListNodupB : List String → Bool
  | [] => true
  | x :: xs => !(xs.any fun y => y == x) && sfListNodupB xs

private theorem sfAddIndLayer3a_nodup_bool :
    sfListNodupB (lkSfIndLayer_fns.map Fn.name) = true := by
  t_kernel_rfl

private theorem nodup_of_sfListNodupB : ∀ {xs : List String}, sfListNodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [sfListNodupB, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_sfListNodupB h.2⟩
    have ha : (xs.any fun y => y == x) = true := List.any_eq_true.mpr ⟨x, hmem, by simp⟩
    rw [ha] at h; cases h.1

public section

/-- All `14` real compiled SingleFile inductive wrapper/helper/callback/entrypoint C0 `Fn`s:
`6` helpers (`lk_sf_tc_err_to_ad_err`, `lk_sf_ind_err_to_ad_err`, `lk_sf_resolve_ind_err`,
`lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`, `lk_sf_free_tc`), ALL `6` `LkIndTcOps` callbacks
(`lk_sf_ind_{whnf,infer,check,ensure_sort,ensure_type,is_def_eq}`), plus
`lk_sf_ad_add_inductive_run` and `lk_sf_ad_add_inductive`! -/
@[expose] def sfAddIndWrapperFns : List Fn :=
  lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns

theorem sfAddIndWrapperFns_length : sfAddIndWrapperFns.length = 14 := rfl

theorem sfAddIndLayer3a_length : lkSfIndLayer_fns.length = 108 := rfl

/-- Every `Fn` in Layer 3a (`lkSfIndLayer_fns`, `108` fns: `12` `lkSfIndHelperSrc_fns` (`6` helpers
+ `6` `lk_sf_ind_*`) + `69` `lkInd_fns` + `25` `lkIndNested_fns` + `2`
`lk_sf_ad_add_inductive{_run}`) belongs literally to `lkSfFullMod.fns` (`0` mocks!). -/
theorem sfAddIndLayer3a_sub_lkSfFullMod :
    ∀ f ∈ lkSfIndLayer_fns, f ∈ lkSfFullMod.fns := fun f hf => by
  dsimp only [lkSfFullMod]
  exact List.mem_append_left _ (List.mem_append_right _ hf)

/-- Every `Fn` in Layer 3a (`lkSfIndLayer_fns`, `108` fns) belongs literally to
`lkSfFullSwarMod.fns` (`0` mocks!). -/
theorem sfAddIndLayer3a_sub_lkSfFullSwarMod :
    ∀ f ∈ lkSfIndLayer_fns, f ∈ lkSfFullSwarMod.fns := fun f hf => by
  dsimp only [lkSfFullSwarMod]
  exact List.mem_append_left _ (List.mem_append_right _ hf)

/-- Every wrapper `Fn` in `sfAddIndWrapperFns` (`14` fns) belongs literally to BOTH
`lkSfFullMod.fns` and `lkSfFullSwarMod.fns`. -/
theorem sfAddIndWrapperFns_sub_fullMods :
    (∀ f ∈ sfAddIndWrapperFns, f ∈ lkSfFullMod.fns) ∧
    (∀ f ∈ sfAddIndWrapperFns, f ∈ lkSfFullSwarMod.fns) := by
  have hSub : ∀ f ∈ sfAddIndWrapperFns, f ∈ lkSfIndLayer_fns := fun f hf => by
    dsimp only [sfAddIndWrapperFns, lkSfIndLayer_fns] at hf ⊢
    rcases List.mem_append.mp hf with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))
    · exact List.mem_append_right _ h2
  exact ⟨fun f hf => sfAddIndLayer3a_sub_lkSfFullMod f (hSub f hf),
    fun f hf => sfAddIndLayer3a_sub_lkSfFullSwarMod f (hSub f hf)⟩

/-- Direct literal membership of the key inductive C0 entrypoints and all `6` `lk_sf_ind_*`
callbacks in `lkSfFullMod.fns` and `lkSfFullSwarMod.fns`. -/
theorem sfAddIndKeyFns_mem_fullMods :
    let keyFns : List Fn :=
      [ lk_sf_ad_add_inductive, lk_sf_ad_add_inductive_run
      , lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check
      , lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq
      , lk_env_add_inductive, lean__env_add_inductive
      , lean__add_inductive_core, lk_ind_add_core, lean__precheck_decl ]
    (∀ f ∈ keyFns, f ∈ lkSfFullMod.fns) ∧
    (∀ f ∈ keyFns, f ∈ lkSfFullSwarMod.fns) := by
  intro keyFns
  have hmem : ∀ f ∈ keyFns, f ∈ lkSfIndLayer_fns := by
    intro f hf
    have hH : ∀ g ∈ lkSfIndHelperSrc_fns, g ∈ lkSfIndLayer_fns := fun g hg =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))
    have hI : ∀ g ∈ lkInd_fns, g ∈ lkSfIndLayer_fns := fun g hg =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg))
    have hN : ∀ g ∈ lkIndNested_fns, g ∈ lkSfIndLayer_fns := fun g hg =>
      List.mem_append_left _ (List.mem_append_right _ hg)
    have hA : ∀ g ∈ lkSfAddIndSrc_fns, g ∈ lkSfIndLayer_fns := fun g hg =>
      List.mem_append_right _ hg
    simp only [keyFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA _ (by simp [lkSfAddIndSrc_fns])
    · exact hA _ (by simp [lkSfAddIndSrc_fns])
    · exact hH _ (by simp [lkSfIndHelperSrc_fns])
    · exact hH _ (by simp [lkSfIndHelperSrc_fns])
    · exact hH _ (by simp [lkSfIndHelperSrc_fns])
    · exact hH _ (by simp [lkSfIndHelperSrc_fns])
    · exact hH _ (by simp [lkSfIndHelperSrc_fns])
    · exact hH _ (by simp [lkSfIndHelperSrc_fns])
    · exact hN _ (by simp [lkIndNested_fns, lkIndNestedEntrySrc_fns])
    · exact hN _ (by simp [lkIndNested_fns, lkIndNestedEntrySrc_fns])
    · exact hI _ (by simp [lkInd_fns, lkIndRecCheckSrc_fns])
    · exact hI _ (by simp [lkInd_fns, lkIndRecCheckSrc_fns])
    · exact hI _ (by simp [lkInd_fns, lkIndPreCheckSrc_fns])
  exact ⟨fun f hf => sfAddIndLayer3a_sub_lkSfFullMod f (hmem f hf),
    fun f hf => sfAddIndLayer3a_sub_lkSfFullSwarMod f (hmem f hf)⟩

theorem sfAddIndWrapperFns_nodup : (sfAddIndWrapperFns.map Fn.name).Nodup := by
  decide

theorem sfAddIndLayer3a_nodup : (lkSfIndLayer_fns.map Fn.name).Nodup :=
  nodup_of_sfListNodupB sfAddIndLayer3a_nodup_bool

theorem lkSfIndLayerMod_checkAcyclicTrie_snap :
    lkSfIndLayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

/-- Zero-shadowing disjointness (`t_kernel_rfl`): none of the `14` inductive wrapper/callback/entry
functions collides with `lkTcFullRecMod` (`102` fns), `sfAssemblyCoreMod` (`804` fns),
`lkTcStateLiveCertMod` (`336` fns), `lkInd_fns` (`69` fns), `lkIndNested_fns` (`25` fns), or
`lkSfAdCbSrc_fns` (`4` fns). -/
theorem sfAddIndWrapperFns_zero_shadowing :
    (∀ f ∈ sfAddIndWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (∀ f ∈ sfAddIndWrapperFns, f.name ∉ sfAssemblyCoreMod.fns.map Fn.name) ∧
    (∀ f ∈ sfAddIndWrapperFns, f.name ∉ lkTcStateLiveCertMod.fns.map Fn.name) ∧
    (∀ f ∈ sfAddIndWrapperFns, f.name ∉ lkInd_fns.map Fn.name) ∧
    (∀ f ∈ sfAddIndWrapperFns, f.name ∉ lkIndNested_fns.map Fn.name) ∧
    (∀ f ∈ sfAddIndWrapperFns, f.name ∉ lkSfAdCbSrc_fns.map Fn.name) := by
  have hOf : ∀ {fs : List Fn} {f : Fn},
      (!(fs.any fun g => g.name == f.name)) = true → f.name ∉ fs.map Fn.name := by
    intro fs f h hmem
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    have ha : (fs.any fun g => g.name == f.name) = true :=
      List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgn⟩
    rw [ha] at h; cases h
  refine ⟨fun f hf => hOf (List.all_eq_true.mp sfAddIndWrapper_disj_fullRec_bool f hf),
    fun f hf => hOf (List.all_eq_true.mp sfAddIndWrapper_disj_coreMod_bool f hf),
    fun f hf => hOf (List.all_eq_true.mp sfAddIndWrapper_disj_liveCert_bool f hf),
    fun f hf => hOf (by
      have h := List.all_eq_true.mp sfAddIndWrapper_disj_ind_bool f hf
      simp only [Bool.and_eq_true] at h; exact h.1.1),
    fun f hf => hOf (by
      have h := List.all_eq_true.mp sfAddIndWrapper_disj_ind_bool f hf
      simp only [Bool.and_eq_true] at h; exact h.1.2),
    fun f hf => hOf (by
      have h := List.all_eq_true.mp sfAddIndWrapper_disj_ind_bool f hf
      simp only [Bool.and_eq_true] at h; exact h.2)⟩

/-- Zero-shadowing disjointness (`t_kernel_rfl`): all `108` functions in `lkSfIndLayer_fns` are
disjoint from `lkTcFullRecMod` (`102` fns) and `lkSfAdCbSrc_fns` (`4` fns). -/
theorem sfAddIndLayer3a_zero_shadowing :
    (∀ f ∈ lkSfIndLayer_fns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (∀ f ∈ lkSfIndLayer_fns, f.name ∉ lkSfAdCbSrc_fns.map Fn.name) := by
  have hOf : ∀ {fs : List Fn} {f : Fn},
      (!(fs.any fun g => g.name == f.name)) = true → f.name ∉ fs.map Fn.name := by
    intro fs f h hmem
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    have ha : (fs.any fun g => g.name == f.name) = true :=
      List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgn⟩
    rw [ha] at h; cases h
  refine ⟨fun f hf => hOf (by
      have h := List.all_eq_true.mp sfAddIndLayer3a_disj_fullRec_bool f hf
      simp only [Bool.and_eq_true] at h; exact h.1),
    fun f hf => hOf (by
      have h := List.all_eq_true.mp sfAddIndLayer3a_disj_fullRec_bool f hf
      simp only [Bool.and_eq_true] at h; exact h.2)⟩

/-! ## 2. `LkLiveHeapExtCore`, `lkConcreteHeapDenExt`, & Freeing-Safe `SfMHeapExtFrameOk` -/

/-- Exact-footprint `MultiHeapInv rt`-backed live-object heap invariant owning `lkDelStackMem`
inside the core (`rm.delLen = 0`). Strictly refines `LkLiveHeapInvCore rt H` while keeping
`rm.delStack` spatially separated from every external frame `P` and caller-owned scratch block! -/
@[expose] def LkLiveHeapExtCore (rt : BitVec 64) (H : LkHeapMap) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (addrs : List (BitVec 64)) (dsRest : List (BitVec 64)) (dsCapBytes : Nat),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    rm.delLen = 0 ∧
    (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
    (0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ dsRest.length = rm.delCap ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ live rm.delStack = some dsCapBytes) ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
     lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) m


theorem lkLiveHeapExtCore_to_core {rt : BitVec 64} {H : LkHeapMap} {P : Mem 64 → Prop}
    {m : Mem 64} (h : (LkLiveHeapExtCore rt H ⋆ P) m) :
    ∃ Fds : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ P ⋆ Fds) m := by
  obtain ⟨mC, mP, hu, hd,
    ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hwf, _, _, _, hmC⟩, hP⟩ := sep_iff.mp h
  have h1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
      (P ⋆ lkDelStackMem rm [] dsRest dsCapBytes)) m := by
    have t := sep_iff.mpr ⟨mC, mP, hu, hd, hmC, hP⟩; fperm t
  have h2 := sep_mono (P' := LkLiveHeapInvCore rt H)
    (fun _ hc => ⟨regs, live, rm, addrs, hnd, hdom, hwf, hc⟩) h1
  exact ⟨lkDelStackMem rm [] dsRest dsCapBytes, by fperm h2⟩

theorem lkLiveHeapExtCore_to_inv {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (LkLiveHeapExtCore rt H ⋆ F) m) : LkLiveHeapInv rt H m := by
  obtain ⟨Fds, h1⟩ := lkLiveHeapExtCore_to_core h
  exact ⟨F ⋆ Fds, by fperm h1⟩

theorem lkTwoZoneExt_to_liveHeapExtCore {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) :
    (LkLiveHeapExtCore rt H ⋆ F) m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hCore : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs) ⋆ F) m := by
    dsimp only [LkZoneCoreData.mem] at hmW
    have hPers : LkPersistMem LkPersistMap.empty = emp := by
      funext x; apply propext; constructor
      · rintro ⟨paddrs, _, hdomP, _, hmemP⟩
        cases paddrs with
        | nil => exact hmemP
        | cons a _ =>
          have ⟨_, hc⟩ := (hdomP a).mpr List.mem_cons_self
          cases hc
      · intro hx
        exact ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
          (fun _ _ h => by cases h), hx⟩
    have hQ : lkHeapObjsMem LkHeapMap.empty [] = emp := rfl
    rw [hPers, hQ] at hmW; fperm hmW
  exact sep_mono (P' := LkLiveHeapExtCore rt H)
    (fun _ hc => ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes,
      w.nd, w.domH, fun p o hp =>
        let hw := w.objWf p o (Or.inl hp)
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
         hcs p o hp, hw.2.2.2.2.2.2⟩,
      w.delLen, w.cap0, fun hpos =>
        let ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
        ⟨h1, by simpa using h5, h3, h4, h2⟩, hc⟩) hCore

/-- `del_stack`-owning tracked-`LkHeapMap` concrete `LkConcreteHeapDen rt`: identical denotations
to `lkConcreteHeapDen rt`, with `heapCore := LkLiveHeapExtCore rt`! -/
@[expose] def lkConcreteHeapDenExt (rt : BitVec 64) : LkConcreteHeapDen rt :=
  { lkConcreteHeapDen rt with
    heapCore := LkLiveHeapExtCore rt
    heapInv_of_core := fun h => lkLiveHeapExtCore_to_inv h }

theorem sfLiveEnvCore_ext_to_std {rt envPtr : BitVec 64} {H : LkHeapMap} {lkenv : LkEnv}
    {P : Mem 64 → Prop} {m : Mem 64}
    (h : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆ P) m) :
    ∃ Fds : Mem 64 → Prop, (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆ P ⋆ Fds) m := by
  dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen] at h ⊢
  obtain ⟨Fds, h1⟩ := lkLiveHeapExtCore_to_core (by fperm h :
    (LkLiveHeapExtCore rt H ⋆ (lkEnvLiveMem H envPtr lkenv ⋆ P)) m)
  exact ⟨Fds, by fperm h1⟩

theorem sfOpsDenEnvFramed_ext_to_std {rt opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame KeepMeta
      m envPtr lkenv) :
    sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame KeepMeta
      m envPtr lkenv := by
  rcases h with ⟨H, F, hLe, hKm, hsep⟩
  have hsep' : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv ⋆
      (ExtFrame ⋆ F)) m := by fperm hsep
  obtain ⟨m1, m2, hu, hd, ⟨eB, pd, hcore⟩, hEF⟩ := sep_iff.mp hsep'
  dsimp only [lkConcreteHeapDenExt, lkConcreteHeapDen] at hcore
  have hFlat : (LkLiveHeapExtCore rt H ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eB pd ⋆
       lkEnvLiveMem H envPtr lkenv ⋆ ExtFrame ⋆ F)) m := by
    have t := sep_iff.mpr ⟨m1, m2, hu, hd, hcore, hEF⟩; fperm t
  obtain ⟨Fds, hStd⟩ := lkLiveHeapExtCore_to_core hFlat
  have hPack : ((LkLiveHeapInvCore rt H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eB pd ⋆
      lkEnvLiveMem H envPtr lkenv) ⋆ (ExtFrame ⋆ (F ⋆ Fds))) m := by fperm hStd
  have hCoreStd := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr H envPtr lkenv)
    (fun _ hc => ⟨eB, pd, hc⟩) hPack
  exact ⟨H, F ⋆ Fds, hLe, hKm, by fperm hCoreStd⟩

/-- `H`-aware framed `LkEnv` denotation: generalizes `sfOpsDenEnvFramed` so both `ExtFrame` (e.g.
populated-cache `sfTcStateLiveMemH H`) and `KeepMeta` (e.g. `sfTcStateLivePrivOwn rt H stRaw`)
depend on the live heap `H` witnessing `D.heapCore H`! -/
@[expose] def sfOpsDenEnvFramedH {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (ExtFrame : LkHeapMap → Mem 64 → Prop) (KeepMeta : LkHeapMap → Mem 64 → Prop)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (F : Mem 64 → Prop),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    KeepMeta H m ∧
    (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ ExtFrame H ⋆ F) m

/-- `H`-aware framed `LkHeapDen` derived from `sfOpsDenEnvFramedH` (for inner `AddIndFaithfulB`
calls while `ind_st` carries populated caches & shared `ngPfx` tracked against `H`!). -/
@[expose] def sfOpsLkHeapDenFramedH {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (ExtFrame : LkHeapMap → Mem 64 → Prop) (KeepMeta : LkHeapMap → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) : Env.InductiveCicBridge.LkHeapDen :=
  D.toLkHeapDenWith (D.cvalHeapOf opsPtr)
    (fun m p v => ∃ H eE, D.cvalHeapOf opsPtr m H ∧ D.denExpr H p eE ∧
      TrExprS env lkenv lps .empty eE v)
    (fun m p Δ => ∃ H, D.cvalHeapOf opsPtr m H ∧ D.denLctx env lkenv lps H m p Δ)
    (sfOpsDenEnvFramedH D addrs opsPtr H0 Roots ExtFrame KeepMeta)

/-- `H`-aware inductive scratch frame (`SfIndScratchFrameH`): packages `StLiveMem H stRaw ...`
(allowing populated caches + shared `ngPfx` RC-tracked against `H`!) together with `ind_ctx`,
`ind_ops`, and all `3` scratch tails! -/
@[expose] def SfIndScratchFrameH
    (StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (rt pool envPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64)
    (H : LkHeapMap) : Mem 64 → Prop :=
  StLiveMem H stRaw rt pool envPtr ⋆
  (fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
    lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
  lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
  ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw

/-- Core-local predicate wrt `LkLiveHeapExtCore rt H`: modifying memory disjoint from the subheap
witnessing `LkLiveHeapExtCore rt H` preserves `K`. -/
@[expose] def SfHeapExtCoreLocal (rt : BitVec 64) (K : Mem 64 → Prop) : Prop :=
  ∀ {H : LkHeapMap} {m1 m2 mc : Mem 64} {R1 R2 : Mem 64 → Prop},
    LkLiveHeapExtCore rt H mc →
    (Eq mc ⋆ R1) m1 → (Eq mc ⋆ R2) m2 → K m1 → K m2


theorem sfHeapExtCoreLocal_of_coreLocal {rt : BitVec 64} {K : Mem 64 → Prop}
    (hLoc : SfHeapCoreLocal rt K) : SfHeapExtCoreLocal rt K := by
  intro H m1 m2 mc R1 R2 hmc hm1 hm2 hK
  obtain ⟨Fds, hmc'⟩ := lkLiveHeapExtCore_to_core (P := emp) (by rw [sep_emp]; exact hmc)
  obtain ⟨mCore, mRest, hu, hd, hCore, _⟩ :=
    sep_iff.mp (by fperm hmc' : (LkLiveHeapInvCore rt H ⋆ Fds) mc)
  have h1 : (Eq mCore ⋆ (Eq mRest ⋆ R1)) m1 := by
    have t : ((Eq mCore ⋆ Eq mRest) ⋆ R1) m1 :=
      sep_mono (fun _ h => h ▸ sep_iff.mpr ⟨mCore, mRest, hu, hd, rfl, rfl⟩) hm1
    fperm t
  have h2 : (Eq mCore ⋆ (Eq mRest ⋆ R2)) m2 := by
    have t : ((Eq mCore ⋆ Eq mRest) ⋆ R2) m2 :=
      sep_mono (fun _ h => h ▸ sep_iff.mpr ⟨mCore, mRest, hu, hd, rfl, rfl⟩) hm2
    fperm t
  exact hLoc hCore h1 h2 hK

theorem sfScratchOwned_extLocal {rt : BitVec 64}
    {ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hLoc : ∀ sz p, SfHeapExtCoreLocal rt (ScratchOwn sz p))
    (kept : List (BitVec 64 × BitVec 64)) :
    SfHeapExtCoreLocal rt (SfScratchOwned ScratchOwn kept) :=
  fun hmc hm1 hm2 hOwned bp hmem => hLoc bp.1 bp.2 hmc hm1 hm2 (hOwned bp hmem)

theorem sep_sameDom_replace_extCoreLocal {rt : BitVec 64} {H : LkHeapMap}
    {P A1 B1 A2 K : Mem 64 → Prop} {dom : BitVec 64 → Prop} {m mw mR : Mem 64}
    (hLoc : SfHeapExtCoreLocal rt K)
    (hA1 : ∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k)
    (hB1 : ∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k)
    (hP : ((LkLiveHeapExtCore rt H ⋆ P) ⋆ A1) m)
    (hm : (B1 ⋆ Eq mR) m) (hmw : (A2 ⋆ Eq mR) mw) (hK : K m) :
    ((LkLiveHeapExtCore rt H ⋆ P) ⋆ A2) mw ∧ K mw := by
  obtain ⟨mP, mA1, hu1, hd1, hPmP, hAm1⟩ := sep_iff.mp hP
  obtain ⟨mB1, mR0, hu0, hd0, hBm1, hR0⟩ := sep_iff.mp hm
  obtain ⟨mA2, mR2, hu2, hd2, hAm2, hR2⟩ := sep_iff.mp hmw
  subst hR0; subst hR2
  have hmPR : mP = mR := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : dom k
    · have hkA : k ∈ mA1 := (hA1 mA1 hAm1 k).mpr hk
      have hkB : k ∈ mB1 := (hB1 mB1 hBm1 k).mpr hk
      have hnp : k ∉ mP := fun hp =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hp, hkA⟩)
      have hnr : k ∉ mR := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd0 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkB, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hnp, Std.ExtHashMap.getElem?_eq_none hnr]
    · have hkA : k ∉ mA1 := fun h => hk ((hA1 mA1 hAm1 k).mp h)
      have hkB : k ∉ mB1 := fun h => hk ((hB1 mB1 hBm1 k).mp h)
      have hm1 : m[k]? = mP[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkA, Option.none_or]
      have hm0 : m[k]? = mR[k]? := by
        rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkB, Option.or_none]
      exact hm1.symm.trans hm0
  subst hmPR
  obtain ⟨mc, mPr, huP, hdP, hmc, hPr⟩ := sep_iff.mp hPmP
  have hmEq1 : (Eq mc ⋆ (Eq mPr ⋆ Eq mA1)) m := by
    have t : ((Eq mc ⋆ Eq mPr) ⋆ Eq mA1) m :=
      sep_iff.mpr ⟨mP, mA1, hu1, hd1, sep_iff.mpr ⟨mc, mPr, huP, hdP, rfl, rfl⟩, rfl⟩
    fperm t
  have hmEq2 : (Eq mc ⋆ (Eq mPr ⋆ Eq mA2)) mw := by
    have t : (Eq mA2 ⋆ (Eq mc ⋆ Eq mPr)) mw :=
      sep_iff.mpr ⟨mA2, mP, hu2, hd2, rfl, sep_iff.mpr ⟨mc, mPr, huP, hdP, rfl, rfl⟩⟩
    fperm t
  have hRes : ((LkLiveHeapExtCore rt H ⋆ P) ⋆ A2) mw := by
    have hcomm : (Eq mP ⋆ A2) mw := by
      rw [sep_comm]; exact sep_iff.mpr ⟨mA2, mP, hu2, hd2, hAm2, rfl⟩
    exact sep_mono (P := Eq mP) (P' := LkLiveHeapExtCore rt H ⋆ P) (fun _ h => h ▸ hPmP) hcomm
  exact ⟨hRes, hLoc hmc hmEq1 hmEq2 hK⟩

theorem sep_fixed_sameDom_replace_extCoreLocal {rt : BitVec 64} {H : LkHeapMap}
    {P Fixed A1 B1 A2 K : Mem 64 → Prop} {dom : BitVec 64 → Prop} {m mw mRm : Mem 64}
    (hLoc : SfHeapExtCoreLocal rt K)
    (hFixDet : ∀ mf1 mf2, Fixed mf1 → Fixed mf2 → mf1 = mf2)
    (hA1 : ∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k)
    (hB1 : ∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k)
    (hP : ((LkLiveHeapExtCore rt H ⋆ P) ⋆ A1) m)
    (hm : (Fixed ⋆ B1 ⋆ Eq mRm) m) (hmw : (Fixed ⋆ A2 ⋆ Eq mRm) mw) (hK : K m) :
    ((LkLiveHeapExtCore rt H ⋆ P) ⋆ A2) mw ∧ K mw := by
  have hm' : (B1 ⋆ (Fixed ⋆ Eq mRm)) m := by fperm hm
  have hmw' : (A2 ⋆ (Fixed ⋆ Eq mRm)) mw := by fperm hmw
  obtain ⟨mB, mK1, hu1, hd1, hB, hK1⟩ := sep_iff.mp hm'
  obtain ⟨mf1, mr1, huk1, _, hf1, hreq1⟩ := sep_iff.mp hK1
  obtain ⟨mA, mK2, hu2, hd2, hA, hK2⟩ := sep_iff.mp hmw'
  obtain ⟨mf2, mr2, huk2, _, hf2, hreq2⟩ := sep_iff.mp hK2
  subst hreq1; subst hreq2
  have hfeq : mf1 = mf2 := hFixDet mf1 mf2 hf1 hf2
  subst hfeq
  have hkeq : mK1 = mK2 := huk1.symm.trans huk2
  subst hkeq
  exact sep_sameDom_replace_extCoreLocal hLoc hA1 hB1 hP
    (sep_iff.mpr ⟨mB, mK1, hu1, hd1, hB, rfl⟩)
    (sep_iff.mpr ⟨mA, mK1, hu2, hd2, hA, rfl⟩) hK

theorem sfOpsDenEnvFramed_ext_err_replace {rt : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {m mw mR : Mem 64} {oldE newE : BitVec 32}
    (hLoc : SfHeapExtCoreLocal rt KeepMeta)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame KeepMeta
      m envPtr lkenv)
    (hm : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) newE ⋆ Eq mR) mw) :
    sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame KeepMeta
      mw envPtr lkenv := by
  rcases hEnv with ⟨H, F, hLe, hKm, hsep⟩
  have hsep' : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv ⋆
      (ExtFrame ⋆ F)) m := by fperm hsep
  obtain ⟨m1, m2, hu, hd, ⟨errBuf, pad, hcore⟩, hEF⟩ := sep_iff.mp hsep'
  let opsNoErr : Mem 64 → Prop :=
    cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
    cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
    cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
    cell (t := i32) (opsPtr + 52#64) pad
  have h1 : ((LkLiveHeapExtCore rt H ⋆ (opsNoErr ⋆ lkEnvLiveMem H envPtr lkenv ⋆ ExtFrame ⋆ F)) ⋆
      cell (t := i32) (opsPtr + 48#64) errBuf) m := by
    have t : ((LkLiveHeapExtCore rt H ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        lkEnvLiveMem H envPtr lkenv) ⋆ (ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hcore, hEF⟩
    unfold lkAddDeclTcOpsMem at t; dsimp only [opsNoErr]; fperm t
  obtain ⟨hrep, hKm'⟩ := sep_sameDom_replace_extCoreLocal hLoc
    (dom := fun k => ∃ i : Nat, i < 4 ∧ k = (opsPtr + 48#64) + BitVec.ofNat 64 i)
    (fun _ hc => region_mem_iff (cell_to_region (b := 4) hc))
    (fun _ hc => region_mem_iff (cell_to_region (b := 4) hc))
    h1 hm hmw hKm
  have h2 : ((LkLiveHeapExtCore rt H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx newE pad ⋆
      lkEnvLiveMem H envPtr lkenv) ⋆ (ExtFrame ⋆ F)) mw := by
    unfold lkAddDeclTcOpsMem; dsimp only [opsNoErr] at hrep; fperm hrep
  have h3 := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv)
    (fun _ hc => ⟨newE, pad, hc⟩) h2
  exact ⟨H, F, hLe, hKm', by fperm h3⟩

theorem sfWriteOptU32_preserves_sfOpsDenEnvFramed_ext {rt : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {newE : BitVec 32} {m : Mem 64} {K : Mem 64 → Prop}
    (hLoc : SfHeapExtCoreLocal rt KeepMeta)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame KeepMeta
      m envPtr lkenv)
    (hW : sfWriteOptU32 (opsPtr + 48#64) newE m K) :
    sfWriteOptU32 (opsPtr + 48#64) newE m
      (fun m' => K m' ∧
        sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame KeepMeta
          m' envPtr lkenv) := by
  dsimp only [sfWriteOptU32] at hW ⊢
  by_cases h0 : opsPtr + 48#64 = 0#64
  · rw [ite_eq_left h0] at hW ⊢; exact ⟨hW, hEnv⟩
  · rw [ite_eq_right h0] at hW ⊢
    rcases hW with ⟨old, R, hm, hk⟩
    obtain ⟨mC, mR, hu, hd, hC, hR⟩ := sep_iff.mp hm
    refine ⟨old, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨mC', mR', hu', hd', hC', hR'⟩ := sep_iff.mp hm'; subst hR'
    exact ⟨hk m' (sep_iff.mpr ⟨mC', mR, hu', hd', hC', hR⟩),
      sfOpsDenEnvFramed_ext_err_replace hLoc hEnv
        (sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩) (sep_iff.mpr ⟨mC', mR, hu', hd', hC', rfl⟩)⟩

/-- `LkLiveHeapExtCore`-backed separation-logic allocator framing contract (strictly generalizing
`SfMHeapFrameOk` to track `lkDelStackMem` inside the core!). -/
structure SfMHeapExtFrameOk (rt : BitVec 64)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  mal_mono : SpecMono S_mal
  free_mono : SpecMono S_free
  own_local : ∀ sz p, SfHeapExtCoreLocal rt (ScratchOwn sz p)
  mal_pres :
    ∀ {H : LkHeapMap} {sz : BitVec 64} {P : Mem 64 → Prop}
      {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i64]},
      0 < sz.toNat →
      (LkLiveHeapExtCore rt H ⋆ P) m →
      SfScratchOwned ScratchOwn kept m →
      S_mal (rt, sz, ()) m Q (fun _ _ _ _ => False) →
      S_mal (rt, sz, ()) m
        (fun (p, ()) m' => Q (p, ()) m' ∧
          (p ≠ 0#64 →
            (LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆ ScratchPad sz p ⋆ P) m' ∧
            ScratchOwn sz p m' ∧
            SfScratchOwned ScratchOwn kept m' ∧
            ∀ bp ∈ kept, p ≠ bp.2))
        (fun _ _ _ _ => False)
  free_pres :
    ∀ {H : LkHeapMap} {sz p : BitVec 64} {P : Mem 64 → Prop}
      {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []},
      0 < sz.toNat → p ≠ 0#64 →
      (LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆ ScratchPad sz p ⋆ P) m →
      ScratchOwn sz p m →
      SfScratchOwned ScratchOwn kept m →
      (∀ bp ∈ kept, bp.2 ≠ p) →
      S_free (rt, p, ()) m Q (fun _ _ _ _ => False) →
      S_free (rt, p, ()) m
        (fun () m' => Q () m' ∧
          (LkLiveHeapExtCore rt H ⋆ P) m' ∧
          SfScratchOwned ScratchOwn kept m')
        (fun _ _ _ _ => False)

end

private theorem lkDelStackMem_mem_base {rm : LkRtMeta} {dsRest : List (BitVec 64)}
    {dsCapBytes : Nat} {m : Mem 64} (hpos : 0 < rm.delCap) (hlen : dsRest.length = rm.delCap)
    (hm : lkDelStackMem rm [] dsRest dsCapBytes m) : rm.delStack ∈ m := by
  unfold lkDelStackMem at hm
  rw [ite_eq_right (by omega : rm.delCap ≠ 0), List.nil_append] at hm
  exact sep_mem_of_left hm fun _ ha => mem_dom_of_array64_pos (by omega) ha

private theorem lkHeapObjsMem_obj_mem_base_s {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {q : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      q ∈ addrs → H q = some o → lkHeapObjsMem H addrs m → q ∈ m
  | [], _, _, _, hmem, _, _ => by cases hmem
  | a :: as, q, o, m, hmem, hq, hm => by
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hq] at hm
      exact sep_mem_of_left hm fun _ ho =>
        sep_mem_of_left ho fun _ hh => cell64_mem_base hh
    · exact sep_mem_of_left (sep_cast hm (sep_comm _ _)) fun _ htl =>
        lkHeapObjsMem_obj_mem_base_s hmem' hq htl

private theorem lkHeapObjsMem_mpz_mem_base_s {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {q mpD : BitVec 64} {o : LkHeapObj} {lcap : Nat} {m : Mem 64},
      q ∈ addrs → H q = some o → o.pay.mpzBuf? = some (mpD, lcap) →
      o.pay.Wf o.hdr o.cap → 0 < lcap → lkHeapObjsMem H addrs m → mpD ∈ m
  | [], _, _, _, _, _, hmem, _, _, _, _, _ => by cases hmem
  | a :: as, q, mpD, o, lcap, m, hmem, hq, hmb, hwf, hlpos, hm => by
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hq] at hm
      refine sep_mem_of_left hm fun _ ho =>
        sep_mem_of_left (sep_cast ho (sep_comm _ _)) fun mPay hp => ?_
      cases hpay : o.pay with
      | mpz mpA mpS mpD0 limbs lc0 =>
        rw [hpay] at hmb hwf hp; dsimp only [LkObjPayload.mpzBuf?] at hmb
        by_cases hz : mpD0 = 0#64
        · rw [ite_eq_left hz] at hmb; cases hmb
        · rw [ite_eq_right hz] at hmb
          rcases Prod.mk.inj (Option.some.inj hmb) with ⟨rfl, rfl⟩
          dsimp only [LkObjPayload.atPtr] at hp; rw [ite_eq_right hz] at hp
          have hbuf : (array64 mpD0 limbs ⋆
              region (mpD0 + BitVec.ofNat 64 (limbs.length * 8)) (lc0 - limbs.length * 8) ⋆
              (cell (t := i32) (q + 8#64) mpA ⋆ cell (t := i32) (q + 12#64) mpS ⋆
               cell64 (q + 16#64) mpD0 ⋆ region (q + 24#64) (o.cap - 24))) mPay := by fperm hp
          cases limbs with
          | nil =>
            simp only [array64_nil, emp_sep, List.length_nil, Nat.zero_mul,
              BitVec.add_zero, Nat.sub_zero] at hbuf
            exact sep_mem_of_left hbuf fun _ hr => region_mem_base hlpos hr
          | cons l ls =>
            exact sep_mem_of_left hbuf fun _ ha =>
              sep_mem_of_left ha fun _ hb =>
                mem_dom_of_array64_pos (xs := l :: ls) (Nat.zero_lt_succ _) hb
      | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
      | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
        rw [hpay] at hmb; cases hmb
    · exact sep_mem_of_left (sep_cast hm (sep_comm _ _)) fun _ htl =>
        lkHeapObjsMem_mpz_mem_base_s hmem' hq hmb hwf hlpos htl

private theorem sfLiveExtCore_free_raw_cap {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hpNe : p ≠ 0#64) (hcapPos : 0 < cap)
    (hCore : (LkLiveHeapExtCore rt H ⋆ region p cap ⋆ P) m)
    (hLiveP : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live p = some cap)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hNeKept : ∀ bp ∈ kept, bp.2 ≠ p)
    (hFree : c0MheapFreeSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapFreeSpec (rt, p, ()) m
      (fun () m' => Q () m' ∧ (LkLiveHeapExtCore rt H ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        ∀ q cq, q ≠ p →
          (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
          ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq)
      (fun _ _ _ _ => False) := by
  rcases hFree with ⟨regs1, live1, R1, hbr1⟩
  rw [ite_eq_right hpNe] at hbr1
  rcases hbr1 with ⟨cap1, hlv1, hm1, hk1⟩
  obtain ⟨mCore, mRestA, huCA, hdCA,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hCoreM⟩, hRestA⟩ :=
    sep_iff.mp (by fperm hCore : (LkLiveHeapExtCore rt H ⋆ (region p cap ⋆ P)) m)
  have hm0 : (MultiHeapInv rt regs0 live0 ⋆
      (region p cap ⋆ lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
       lkHeapObjsMem H addrs0 ⋆ P)) m := by
    have t := sep_iff.mpr ⟨mCore, mRestA, huCA, hdCA, hCoreM, hRestA⟩; fperm t
  obtain ⟨mRest0, hm0Eq, hRest0⟩ := sep_tighten_r hm0
  have hm1Grp : (MultiHeapInv rt regs1 live1 ⋆ (region p cap1 ⋆ R1)) m := by fperm hm1
  obtain ⟨mRest1, hm1Eq, hRest1⟩ := sep_tighten_r hm1Grp
  obtain ⟨rfl, rfl, hRestEq⟩ := multiHeapInv_det_split hm0Eq hm1Eq
  have hcapEq : cap = cap1 := Option.some.inj ((hLiveP regs0 live0 _ hm0).symm.trans hlv1)
  subst hcapEq
  obtain ⟨mR1, hRest1Eq, hR1⟩ := sep_tighten_r hRest1
  obtain ⟨mP0, hRest0Eq, hP0⟩ := sep_tighten_r (by
    have t := hRestEq ▸ hRest0; fperm t :
    (region p cap ⋆ (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
      lkHeapObjsMem H addrs0 ⋆ P)) mRest1)
  have hmP0Eq : mP0 = mR1 :=
    sep_fixedDom_cancel (hasFixedDom_region p cap) (hasFixedDom_region p cap) hRest0Eq hRest1Eq
  have hCoreDisj : (∀ q o, H q = some o → q ≠ p ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ p) ∧
      (0 < rm0.delCap → rm0.delStack ≠ p) := by
    obtain ⟨_, _, _, _, hMhOnly, _⟩ := sep_iff.mp hm1Eq
    have hRegObjs : (region p cap ⋆ lkHeapObjsMem H addrs0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
        (lkRtMetaMem rt rm0 ⋆ P)) mRest1 := by have t := hRestEq ▸ hRest0; fperm t
    refine ⟨fun q o hqo => ?_, fun hpos heq => ?_⟩
    · have hqm : q ∈ addrs0 := (hdom q).mp ⟨o, hqo⟩
      have hqp : q ≠ p := fun heq => by
        subst heq
        exact sep_disjoint_mem_ne (by fperm hRegObjs : (region q cap ⋆ (lkHeapObjsMem H addrs0 ⋆
          (lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkRtMetaMem rt rm0 ⋆ P))) mRest1)
          (fun _ hr => region_mem_base hcapPos hr)
          (fun _ ho => sep_mem_of_left ho fun _ h => lkHeapObjsMem_obj_mem_base_s hqm hqo h) rfl
      refine ⟨hqp, fun mpD lcap hmb => ?_⟩
      have w := hwf q o hqo
      have hl16 : 16 ≤ lcap := multiHeapInv_live_ge16 hMhOnly (w.2.2.2.2.2.2.2 mpD lcap hmb).2.2
      exact fun heq => by
        subst heq
        exact sep_disjoint_mem_ne (by fperm hRegObjs : (region mpD cap ⋆
          (lkHeapObjsMem H addrs0 ⋆
           (lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkRtMetaMem rt rm0 ⋆ P))) mRest1)
          (fun _ hr => region_mem_base hcapPos hr)
          (fun _ ho => sep_mem_of_left ho fun _ h =>
            lkHeapObjsMem_mpz_mem_base_s hqm hqo hmb w.2.2.2.2.2.1 (by omega) h) rfl
    · have hlenD := (hcp hpos).2.1
      exact sep_disjoint_mem_ne (by rw [← heq] at hRegObjs; fperm hRegObjs :
        (region rm0.delStack cap ⋆ (lkDelStackMem rm0 [] dsR0 dsC0 ⋆
          (lkHeapObjsMem H addrs0 ⋆ lkRtMetaMem rt rm0 ⋆ P))) mRest1)
        (fun _ hr => region_mem_base hcapPos hr)
        (fun _ hd => sep_mem_of_left hd fun _ h => lkDelStackMem_mem_base hpos hlenD h) rfl
  have hKeptLv : ∀ bp ∈ kept, live0 bp.2 = some (allocCap bp.1.toNat) := by
    intro bp hbp
    obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwn bp hbp
    obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
    obtain ⟨_, hlvEqB, _⟩ := multiHeapInv_det_split hm0Eq hmBEq
    rwa [hlvEqB]
  refine ⟨regs0, live0, Eq mR1, ?_⟩; rw [ite_eq_right hpNe]
  have hm1Eq' : (MultiHeapInv rt regs0 live0 ⋆ region p cap ⋆ Eq mR1) m := by
    obtain ⟨mMh, mR, hu, hd, hMh, rfl⟩ := sep_iff.mp hm1Eq
    have t : (MultiHeapInv rt regs0 live0 ⋆ (region p cap ⋆ Eq mR1)) m :=
      sep_iff.mpr ⟨mMh, mRest1, hu, hd, hMh, hRest1Eq⟩
    fperm t
  refine ⟨cap, hlv1, hm1Eq', fun regs' m' hgeom hm' => ?_⟩
  refine ⟨hk1 regs' m' hgeom (sep_mono_r (fun _ h => h ▸ hR1) hm'), ?_, ?_, ?_⟩
  · have hm'P : ((MultiHeapInv rt regs' (live0.erase p) ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆ P) m' := by
      have t : (MultiHeapInv rt regs' (live0.erase p) ⋆
          (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
           lkHeapObjsMem H addrs0 ⋆ P)) m' :=
        sep_mono_r (fun _ h => h ▸ (hmP0Eq ▸ hP0)) hm'
      fperm t
    exact sep_mono (fun _ hc => ⟨regs', live0.erase p, rm0, addrs0, dsR0, dsC0,
      hnd, hdom, fun q o hqo => by
        have w := hwf q o hqo
        have ⟨hqp, hmp⟩ := hCoreDisj.1 q o hqo
        exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, hqp, w.2.2.2.2.1],
          w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmb =>
          let wm := w.2.2.2.2.2.2.2 mpD lcap hmb
          ⟨wm.1, wm.2.1, by simp [AllocMap.erase, hmp mpD lcap hmb, wm.2.2]⟩⟩,
      hd0, hc0, fun hpos => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hcp hpos
        exact ⟨h1, h2, h3, h4, by simp [AllocMap.erase, hCoreDisj.2 hpos, h5]⟩, hc⟩) hm'P
  · intro bp hbp
    exact ⟨regs', live0.erase p, Eq mR1, hm',
      by simp [AllocMap.erase, hNeKept bp hbp, hKeptLv bp hbp]⟩
  · intro q cq hqp hq0 regsA liveA RA hm'A
    have hqLv : live0 q = some cq := hq0 regs0 live0 _ hm0
    obtain ⟨_, hm'Eq, _⟩ := sep_tighten_r hm'
    obtain ⟨_, hm'AEq, _⟩ := sep_tighten_r hm'A
    obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm'Eq hm'AEq
    rw [← hlvEq]; simp [AllocMap.erase, hqp, hqLv]

public section

/-- **Concrete Zero-Mock `SfMHeapExtFrameOk`**: directly from verbatim `c0MheapMallocSpec` and
`c0MheapFreeSpec` (`MultiHeap.lean:210-255`) over `LkLiveHeapExtCore rt H`! -/
theorem sfMHeapExtFrameOk_real (rt : BitVec 64) :
    SfMHeapExtFrameOk rt c0MheapMallocSpec c0MheapFreeSpec sfScratchPad (sfScratchOwn rt) where
  mal_mono := c0MheapMallocSpec_mono_d2
  free_mono := c0MheapFreeSpec_mono_d2
  own_local := fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p)
  mal_pres := by
    intro H sz P kept m Q hszPos hCore hOwned ⟨regs1, live1, R1, hm1, hk1⟩
    obtain ⟨mCore, mP, huCP, hdCP,
      ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hCoreM⟩, hPmP⟩ :=
      sep_iff.mp hCore
    have hm0 : (MultiHeapInv rt regs0 live0 ⋆
        (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
         lkHeapObjsMem H addrs0 ⋆ P)) m := by
      have t := sep_iff.mpr ⟨mCore, mP, huCP, hdCP, hCoreM, hPmP⟩; fperm t
    obtain ⟨mRest0, hm0Eq, hRest0⟩ := sep_tighten_r hm0
    obtain ⟨mR1, hm1Eq, hR1⟩ := sep_tighten_r hm1
    obtain ⟨rfl, rfl, hEqRest⟩ := multiHeapInv_det_split hm0Eq hm1Eq
    refine ⟨regs0, live0, Eq mR1, hm1Eq, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm'⟩ |
      ⟨regs', cap, hgeom, hpNe, hpAl, hleSz, hcapEq, hge16, hmod16, hnw, hliveNone, hm'⟩
    · exact ⟨hk1 0#64 m' (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ hR1) hm'⟩),
        fun h0 => absurd rfl h0⟩
    · have hQ : Q (p, ()) m' :=
        hk1 p m' (Or.inr ⟨regs', cap, hgeom, hpNe, hpAl, hleSz, hcapEq, hge16, hmod16, hnw,
          hliveNone, sep_mono_r (fun _ h => h ▸ hR1) hm'⟩)
      refine ⟨hQ, fun _ => ?_⟩
      have hm'P : (MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap ⋆
          lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
          lkHeapObjsMem H addrs0 ⋆ P) m' := by
        have t : ((MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap) ⋆
            (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
             lkHeapObjsMem H addrs0 ⋆ P)) m' :=
          sep_mono_r (fun _ hr => hr ▸ (hEqRest ▸ hRest0)) hm'
        fperm t
      have hfitCap : cap ≤ 2 ^ 64 := by omega
      have hregSp : region p cap =
          (region p sz.toNat ⋆ region (p + sz) (cap - sz.toNat)) := by
        have h := (region_merge_eq (a := p) (by omega : sz.toNat + (cap - sz.toNat) = cap)
          hfitCap).symm
        simpa [BitVec.ofNat_toNat] using h
      have hm'Sp : ((MultiHeapInv rt regs' (live0.insert p cap) ⋆ lkRtMetaMem rt rm0 ⋆
          lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆ region p sz.toNat ⋆
          region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆ P) m' := by
        have h1 : (MultiHeapInv rt regs' (live0.insert p cap) ⋆
            (region p sz.toNat ⋆ region (p + sz) (cap - sz.toNat)) ⋆
            lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
            lkHeapObjsMem H addrs0 ⋆ P) m' := by rwa [hregSp] at hm'P
        rw [← hcapEq]; fperm h1
      have hCore' : (LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m' := by
        have h1 : (LkLiveHeapExtCore rt H ⋆ (region p sz.toNat ⋆
            region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆ P)) m' :=
          sep_mono (fun _ hc => ⟨regs', live0.insert p cap, rm0, addrs0, dsR0, dsC0,
            hnd, hdom, fun q o ho => by
              have w := hwf q o ho
              have hqp : q ≠ p := fun heq => by rw [heq, hliveNone] at w; cases w.2.2.2.2.1
              refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
                by rw [AllocMap.insert_ne _ hqp]; exact w.2.2.2.2.1,
                w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lc hmb => ?_⟩
              have wm := w.2.2.2.2.2.2.2 mpD lc hmb
              have hmp : mpD ≠ p := fun heq => by rw [heq, hliveNone] at wm; cases wm.2.2
              exact ⟨wm.1, wm.2.1, by rw [AllocMap.insert_ne _ hmp]; exact wm.2.2⟩,
            hd0, hc0, fun hpos => by
              obtain ⟨h1, h2, h3, h4, h5⟩ := hcp hpos
              have hdp : rm0.delStack ≠ p := fun heq => by rw [heq, hliveNone] at h5; cases h5
              exact ⟨h1, h2, h3, h4, by rw [AllocMap.insert_ne _ hdp]; exact h5⟩, hc⟩)
            (by fperm hm'Sp)
        have h2 := sep_mono (P' := sfScratchPad sz p)
          (fun _ hr => ⟨hcapEq ▸ hleSz, by omega, hr⟩)
          (by fperm h1 : (region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆
            (LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆ P)) m')
        fperm h2
      have hOwnP : sfScratchOwn rt sz p m' :=
        ⟨regs', live0.insert p cap, _, by fperm hm'P, by rw [AllocMap.insert_self, hcapEq]⟩
      have hKeptNe : ∀ bp ∈ kept, p ≠ bp.2 ∧ live0 bp.2 = some (allocCap bp.1.toNat) := by
        intro bp hbp
        obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwned bp hbp
        obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
        obtain ⟨_, hlvEqB, _⟩ := multiHeapInv_det_split hm0Eq hmBEq
        rw [← hlvEqB] at hlvB
        exact ⟨(fun heq => by rw [← heq, hliveNone] at hlvB; cases hlvB), hlvB⟩
      refine ⟨hCore', hOwnP, fun bp hbp => ?_, fun bp hbp => (hKeptNe bp hbp).1⟩
      obtain ⟨hne, hlvB⟩ := hKeptNe bp hbp
      exact ⟨regs', live0.insert p cap, _, by fperm hm'P,
        by rw [AllocMap.insert_ne _ hne.symm]; exact hlvB⟩
  free_pres := by
    intro H sz p P kept m Q hszPos hpNe hCore hOwnP hOwned hNeKept hFree
    obtain ⟨mPad, mNoPad, huPad, hdPad, ⟨hleAc, hfitAc, hregPad⟩, hNoPad⟩ := sep_iff.mp
      (by fperm hCore : (sfScratchPad sz p ⋆ (LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆ P)) m)
    have hregCap : (LkLiveHeapExtCore rt H ⋆ region p (allocCap sz.toNat) ⋆ P) m := by
      have s := sep_iff.mpr ⟨mPad, mNoPad, huPad, hdPad, hregPad, hNoPad⟩
      have t : ((region p sz.toNat ⋆ region (p + sz) (allocCap sz.toNat - sz.toNat)) ⋆
          (LkLiveHeapExtCore rt H ⋆ P)) m := by fperm s
      have hmg := region_merge_eq (a := p) (n1 := sz.toNat) (n2 := allocCap sz.toNat - sz.toNat)
        (n := allocCap sz.toNat) (by omega) hfitAc
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmg
      rw [hmg] at t; fperm t
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
      (sfLiveExtCore_free_raw_cap hpNe (by omega) hregCap (fun regs live R hmR => by
        obtain ⟨regsP, liveP, RP, hmP, hlvP⟩ := hOwnP
        obtain ⟨_, hmEq, _⟩ := sep_tighten_r hmR
        obtain ⟨_, hmPEq, _⟩ := sep_tighten_r hmP
        obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hmEq hmPEq
        rwa [hlvEq]) hOwned hNeKept hFree)
      fun () _ ⟨hq, hc, ho, _⟩ => ⟨hq, hc, ho⟩


/-! ## 3. Freeing-Safe `SfTcStateExtFrameOk`, `LkIndHeapExtFaithful`, & Phase-1 Bridge -/

theorem sfCell64_agree {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

theorem sfCell32_agree {a : BitVec 64} {v1 v2 : BitVec 32} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i32) a v1 ⋆ R1) m) (h2 : (cell (t := i32) a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

/-- Public export of core `c0_mheap_free` framing over `LkLiveHeapExtCore rt H`, including
preservation of `live q = some cq` for every unrelated address `q ≠ p`. -/
theorem sfLiveExtCore_free_raw {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hpNe : p ≠ 0#64) (hcapPos : 0 < cap)
    (hCore : (LkLiveHeapExtCore rt H ⋆ region p cap ⋆ P) m)
    (hLiveP : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live p = some cap)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hNeKept : ∀ bp ∈ kept, bp.2 ≠ p)
    (hFree : c0MheapFreeSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapFreeSpec (rt, p, ()) m
      (fun () m' => Q () m' ∧ (LkLiveHeapExtCore rt H ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        ∀ q cq, q ≠ p →
          (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
          ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq)
      (fun _ _ _ _ => False) :=
  sfLiveExtCore_free_raw_cap hpNe hcapPos hCore hLiveP hOwn hNeKept hFree

/-- Public export of `lkHeapObjsMem` object membership. -/
theorem lkHeapObjsMem_obj_mem {H : LkHeapMap} {addrs : List (BitVec 64)} {q : BitVec 64}
    {o : LkHeapObj} {m : Mem 64} (hmem : q ∈ addrs) (hq : H q = some o)
    (hm : lkHeapObjsMem H addrs m) : q ∈ m :=
  lkHeapObjsMem_obj_mem_base_s hmem hq hm

/-- Public export of `lkHeapObjsMem` mpz buffer membership. -/
theorem lkHeapObjsMem_mpz_mem {H : LkHeapMap} {addrs : List (BitVec 64)} {q mpD : BitVec 64}
    {o : LkHeapObj} {lcap : Nat} {m : Mem 64} (hmem : q ∈ addrs) (hq : H q = some o)
    (hmb : o.pay.mpzBuf? = some (mpD, lcap)) (hwf : o.pay.Wf o.hdr o.cap) (hlpos : 0 < lcap)
    (hm : lkHeapObjsMem H addrs m) : mpD ∈ m :=
  lkHeapObjsMem_mpz_mem_base_s hmem hq hmb hwf hlpos hm

/-- Spatial disjointness of caller-owned scratch blocks `kept` from `StInitMem`'s private
allocations (blocking `sfTcStateFrameOk_freeing_obstruction`): every `bp ∈ kept` is either
`stRaw` itself (never freed by `lk_tc_state_destroy`) or sits inside the separated frame `P`. -/
@[expose] def SfScratchDisjFromTcState (stRaw : BitVec 64) (P : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) : Prop :=
  ∀ bp ∈ kept, bp.2 = stRaw ∨ ∀ mP, P mP → bp.2 ∈ mP

/-- **Freeing-Safe `LkTcState` Framing Contract (`SfTcStateExtFrameOk`)**:
replaces `UnivAddDeclIndWpBase.SfTcStateFrameOk` over `LkLiveHeapExtCore rt H`, bypassing
`sfTcStateFrameOk_freeing_obstruction` via `SfScratchDisjFromTcState stRaw P kept` and
`H`-aware `(StLiveMem H, StPrivOwn H)` supporting **populated caches** (`e.state = 1#32`/`1#64`)
and **shared `ngPfx`** (`rc ≥ 1`)! -/
structure SfTcStateExtFrameOk (rt : BitVec 64)
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop)
    (ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  stInit_mono : SpecMono S_stInit
  stDest_mono : SpecMono S_stDest
  stInit_header :
    ∀ {H : LkHeapMap} {stRaw pool envPtr : BitVec 64} {m : Mem 64},
      StLiveMem H stRaw rt pool envPtr m →
      ∃ R : Mem 64 → Prop,
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m
  stPrivOwn_local :
    ∀ {H : LkHeapMap} {stRaw pool envPtr : BitVec 64} {P A1 B1 A2 : Mem 64 → Prop}
      {dom : BitVec 64 → Prop} {m mw mR : Mem 64},
      (∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k) →
      (∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k) →
      ((LkLiveHeapExtCore rt H ⋆ StLiveMem H stRaw rt pool envPtr ⋆ P) ⋆ A1) m →
      (B1 ⋆ Eq mR) m → (A2 ⋆ Eq mR) mw →
      StPrivOwn H stRaw m → StPrivOwn H stRaw mw
  stInit_pres :
    ∀ {H : LkHeapMap} {stRaw pool envPtr : BitVec 64} {P : Mem 64 → Prop}
      {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]},
      stRaw ≠ 0#64 →
      (LkLiveHeapExtCore rt H ⋆ region stRaw 216 ⋆ P) m →
      SfScratchOwned ScratchOwn kept m →
      S_stInit (stRaw, rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False) →
      S_stInit (stRaw, rt, pool, envPtr, ()) m
        (fun (ok, ()) m' => Q (ok, ()) m' ∧
          (ok ≠ 0#32 →
            (LkLiveHeapExtCore rt H ⋆ StLiveMem H stRaw rt pool envPtr ⋆ P) m' ∧
            StPrivOwn H stRaw m' ∧
            SfScratchOwned ScratchOwn kept m'))
        (fun _ _ _ _ => False)
  stDest_pres_ext :
    ∀ {H : LkHeapMap} {stRaw pool envPtr : BitVec 64} {P F : Mem 64 → Prop}
      {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []},
      (LkLiveHeapExtCore rt H ⋆ StLiveMem H stRaw rt pool envPtr ⋆ P ⋆ F) m →
      StPrivOwn H stRaw m →
      SfScratchOwned ScratchOwn kept m →
      SfScratchDisjFromTcState stRaw P kept →
      S_stDest (stRaw, ()) m Q (fun _ _ _ _ => False) →
      S_stDest (stRaw, ()) m
        (fun () m' => Q () m' ∧
          ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
            H ⊆_heap H' ∧
            (LkLiveHeapExtCore rt H' ⋆ region stRaw 216 ⋆ P ⋆ F') m' ∧
            SfScratchOwned ScratchOwn kept m')
        (fun _ _ _ _ => False)

end

private theorem cell64_det_s {a v : BitVec 64} :
    ∀ m1 m2 : Mem 64, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem indRun_sixCells_det_e (stRaw rt pool envPtr par pH pM pF : BitVec 64) :
    ∀ m1 m2 : Mem 64,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m1 →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m2 →
      m1 = m2 :=
  fun _ _ =>
    sep_det
      (fun _ _ => sep_det
        (fun _ _ => sep_det
          (fun _ _ => sep_det
            (fun _ _ => sep_det cell64_det_s cell64_det_s)
            cell64_det_s)
          cell64_det_s)
        cell64_det_s)
      cell64_det_s

private theorem sfWriteOptU32_mono_e {a : BitVec 64} {e : BitVec 32} {m0 : Mem 64}
    {K1 K2 : Mem 64 → Prop} (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU32 a e m0 K1) :
    sfWriteOptU32 a e m0 K2 := by
  dsimp only [sfWriteOptU32] at h ⊢
  by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

private theorem lkSfAdAddInductiveRunSpec_mono_e {ro : RoState} {S_stDest : Spec [i64] []}
    {S_free : Spec [i64, i64] []} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSd : SpecMono S_stDest) (hFr : SpecMono S_free) (hAi : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0, hk1⟩
  refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0,
    fun m1 hm1 => lkCps_mono hAi (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
      ⟨inE, Ri, hm2, lkCps_mono hSd hd2 fun () _ h3 =>
        lkCps_mono hFr h3 fun () _ h4 =>
          lkCps_mono hFr h4 fun () _ h5 =>
            lkCps_mono hFr h5 fun () _ h6 => sfWriteOptU32_mono_e (fun m7 => hi _ m7) h6⟩⟩

private theorem lkSfAdAddInductiveSpec_mono_e {S_mal : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_stInit : Spec [i64, i64, i64, i64] [i32]}
    {S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hRn : SpecMono S_run) :
    SpecMono (lkSfAdAddInductiveSpec S_mal S_free S_stInit S_run) := by
  rintro ⟨tc, rt, pool, env, decl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfAdAddInductiveSpec] at h ⊢
  by_cases hbad : tc = 0#64 ∨ rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact sfWriteOptU32_mono_e (fun m1 => hi _ m1) h
  rw [ite_eq_right hbad] at h ⊢
  refine lkCps_mono hMa h fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact sfWriteOptU32_mono_e (fun m2 => hi _ m2) h1
  rw [ite_eq_right hst] at h1 ⊢
  refine lkCps_mono hMa h1 fun ⟨ctxRaw, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact lkCps_mono hFr h2 fun () _ h3 => sfWriteOptU32_mono_e (fun m4 => hi _ m4) h3
  rw [ite_eq_right hcx] at h2 ⊢
  refine lkCps_mono hMa h2 fun ⟨opsRaw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact lkCps_mono hFr h3 fun () _ h4 =>
      lkCps_mono hFr h4 fun () _ h5 => sfWriteOptU32_mono_e (fun m6 => hi _ m6) h5
  rw [ite_eq_right hop] at h3 ⊢
  refine lkCps_mono hSi h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact lkCps_mono hFr h4 fun () _ h5 =>
      lkCps_mono hFr h5 fun () _ h6 =>
        lkCps_mono hFr h6 fun () _ h7 => sfWriteOptU32_mono_e (fun m8 => hi _ m8) h7
  rw [ite_eq_right hok] at h4 ⊢
  exact lkCps_mono hRn h4 hi

public section

/-- **Freeing-Safe SingleFile `lk_sf_ad_add_inductive` Separation-Logic Framing Contract
(`LkIndHeapExtFaithful`)**:
Freeing-safe replacement for `UnivAddDeclIndWpBase.LkIndHeapFaithful` bypassing
`SfTcStateFrameOk.stDest_pres` completely! Uses `SfMHeapExtFrameOk` + `SfTcStateExtFrameOk` over
`LkLiveHeapExtCore rt H` (genuinely inhabited by real compiled `c0MheapMallocSpec`,
`c0MheapFreeSpec`, `lkTcStateInitExtSpec`, and freeing `FullWpL1Dec.sfTcStateDestroyGenSpec`!). -/
structure LkIndHeapExtFaithful (rt : BitVec 64)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (addrs : LkTcCallbackAddrs)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop)
    (pool envPtr declPtr opsPtr : BitVec 64) : Prop where
  mheapExt : SfMHeapExtFrameOk rt S_mal S_free ScratchPad ScratchOwn
  tcStateExt : SfTcStateExtFrameOk rt S_stInit S_stDest StLiveMem StPrivOwn ScratchOwn
  addInd_mono : SpecMono S_addInd
  psi_refines_adAddInd :
    ∀ {m : Mem 64} {Q Q' : Post [i32]},
      (lkSfAdAddInductiveSpec S_mal S_free S_stInit
        (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      lkSfAdAddInductiveSpec S_mal S_free S_stInit
        (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q'
        (fun _ _ _ _ => False)) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q' (fun _ _ _ _ => False)

/-- **Freeing-Safe `lk_sf_ad_add_inductive` Phase-1 CPS Walker
(`lkSfAdAddInductiveSpec_phase1_soundB_ext`, ZERO `SfTcStateFrameOk`!)**:
walks `lkSfAdAddInductiveSpec` + `lkSfAdAddInductiveRunSpec` over `LkLiveHeapExtCore rt H` using
`SfMHeapExtFrameOk` + freeing-safe `SfTcStateExtFrameOk` (including `StPrivOwn stRaw` +
`SfScratchDisjFromTcState`), forwarding ALL 6 `SfIndOpsRoMatch` code addresses +
`SfIndScratchFrame` into `hIndF`! -/
theorem lkSfAdAddInductiveSpec_phase1_soundB_ext {rt : BitVec 64}
    {bud : VBudget} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StLiveMem StPrivOwn pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H m => StPrivOwn H stRaw m ∧
            SfScratchOwned ScratchOwn
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    {mw : Mem 64} {Q : Post [i32]}
    (hDenW : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) mw envPtr lkenv)
    (hSpec : lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False)) :
    lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned ScratchOwn kept) m1 envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m1 =>
    Q (rc, ()) m1 ∧
    (rc = 0#32 →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
          (SfScratchOwned ScratchOwn kept) m1 envPtr lkenv' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hErr : ∀ (e : BitVec 32) (m0 : Mem 64), e ≠ 0#32 →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q (e, ()) m1) →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q' (e, ()) m1) :=
    fun _ _ hne => sfWriteOptU32_mono_e fun _ hq => ⟨hq, fun h0 => absurd h0 hne⟩
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hbad : addrs.tcCtx = 0#64 ∨ rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErr 13#32 mw (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  rcases hDenW with ⟨Hw, Fw, hLew, hOwnW, hsepW⟩
  have hsepW' : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr Hw envPtr lkenv ⋆
      (ExtFrame ⋆ Fw)) mw := by fperm hsepW
  obtain ⟨mCoreW, mRestW, huW, hdW, ⟨eW, pW0, hCoreW⟩, hEFw⟩ := sep_iff.mp hsepW'
  let opsMW : Mem 64 → Prop :=
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eW pW0
  let restW : Mem 64 → Prop := opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv ⋆ ExtFrame ⋆ Fw
  have hmCoreW : (LkLiveHeapExtCore rt Hw ⋆ restW) mw := by
    have t : ((LkLiveHeapExtCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
      (ExtFrame ⋆ Fw)) mw := sep_iff.mpr ⟨mCoreW, mRestW, huW, hdW, hCoreW, hEFw⟩
    dsimp only [restW]; fperm t
  refine hHeap.mheapExt.mal_mono _ _ _ _ _ _
    (hHeap.mheapExt.mal_pres (by decide) hmCoreW hOwnW hSpec)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢
  obtain ⟨hm1a, hOwnSt1, hOwnK1, hNeSt⟩ := hSt1 hst
  have hOwn1 : SfScratchOwned ScratchOwn ((216#64, stRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnSt1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapExtCore rt Hw ⋆
      (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m1 := by fperm hm1a
  refine hHeap.mheapExt.mal_mono _ _ _ _ _ _ (hHeap.mheapExt.mal_pres (by decide) hm1 hOwn1 h1)
    fun ⟨ctxRaw, ⟨⟩⟩ m2 ⟨h2, hCx2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact hHeap.mheapExt.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hcx] at h2 ⊢
  obtain ⟨hm2a, hOwnCx2, hOwnK2, hNeCx⟩ := hCx2 hcx
  have hOwn2 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: (216#64, stRaw) :: kept) m2 :=
    fun bp hbp => by
      rcases List.mem_cons.mp hbp with rfl | hmem
      · exact hOwnCx2
      · exact hOwnK2 bp hmem
  have hm2 : (LkLiveHeapExtCore rt Hw ⋆
      (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m2 := by fperm hm2a
  refine hHeap.mheapExt.mal_mono _ _ _ _ _ _ (hHeap.mheapExt.mal_pres (by decide) hm2 hOwn2 h2)
    fun ⟨opsRaw, ⟨⟩⟩ m3 ⟨h3, hOp3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact hHeap.mheapExt.free_mono _ _ _ _ _ _ h3 fun () _ h4 =>
      hHeap.mheapExt.free_mono _ _ _ _ _ _ h4 fun () m5 h5 => hErr 15#32 m5 (by decide) h5
  rw [ite_eq_right hop] at h3 ⊢
  obtain ⟨hm3a, hOwnOp3, hOwnK3, hNeOp⟩ := hOp3 hop
  let kept3 : List (BitVec 64 × BitVec 64) :=
    (56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept
  have hOwn3 : SfScratchOwned ScratchOwn kept3 m3 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnOp3
    · exact hOwnK3 bp hmem
  have hm3 : (LkLiveHeapExtCore rt Hw ⋆ region stRaw 216 ⋆
      (region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
       region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       ScratchPad 216#64 stRaw ⋆ restW)) m3 := by fperm hm3a
  refine hHeap.tcStateExt.stInit_mono _ _ _ _ _ _
    (hHeap.tcStateExt.stInit_pres hst hm3 hOwn3 h3)
    fun ⟨ok, ⟨⟩⟩ m4 ⟨h4, hOk4⟩ => ?_
  dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact hHeap.mheapExt.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hHeap.mheapExt.free_mono _ _ _ _ _ _ h5 fun () _ h6 =>
        hHeap.mheapExt.free_mono _ _ _ _ _ _ h6 fun () m7 h7 => hErr 15#32 m7 (by decide) h7
  rw [ite_eq_right hok] at h4 ⊢
  obtain ⟨hm4All, hPriv4, hOwn4⟩ := hOk4 hok
  rcases h4 with ⟨rtI, poolI, envI, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
    hW, hI, hC, hS, hT, hD, hm4, hk5⟩
  have hStHdr : ∃ Rst, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
      cell64 (stRaw + 16#64) envPtr ⋆ Rst) m4 := by
    obtain ⟨mS, mRest, hu, hd, hS, _⟩ := sep_iff.mp (by fperm hm4All :
      (StLiveMem Hw stRaw rt pool envPtr ⋆ (LkLiveHeapExtCore rt Hw ⋆
        region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        ScratchPad 216#64 stRaw ⋆ restW)) m4)
    obtain ⟨Rs, hRs⟩ := hHeap.tcStateExt.stInit_header hS
    have t := sep_iff.mpr ⟨mS, mRest, hu, hd, hRs, rfl⟩
    exact ⟨Rs ⋆ Eq mRest, by fperm t⟩
  obtain ⟨Rst, hStHdr'⟩ := hStHdr
  have hrtEq : rtI = rt := sfCell64_agree (by fperm hm4) (by fperm hStHdr')
  have hpoolEq : poolI = pool := sfCell64_agree (by fperm hm4) (by fperm hStHdr')
  have henvEq : envI = envPtr := sfCell64_agree (by fperm hm4) (by fperm hStHdr')
  subst rtI; subst poolI; subst envI
  obtain ⟨mBlk4, mRm4, hu4, hd4, hBlk4, hRm4⟩ := sep_iff.mp hm4
  have hm4Eq : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆ lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 ⋆ Eq mRm4) m4 :=
    sep_iff.mpr ⟨mBlk4, mRm4, hu4, hd4, hBlk4, rfl⟩
  refine ⟨rt, pool, envPtr, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Eq mRm4,
    hW, hI, hC, hS, hT, hD, hm4Eq, fun m5 hm5 => ?_⟩
  have hm5Rm := sep_mono_r (fun _ h => h ▸ hRm4) hm5
  have hm4Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
      Eq mRm4) m4 := by fperm hm4Eq
  have hm5Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
      Eq mRm4) m5 := by fperm hm5
  have hDom45 : ∀ ma, (region ctxRaw 40 ⋆ region opsRaw 56) ma →
      ∀ k, k ∈ ma ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h
  have hDom45b : ∀ mb, (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) mb →
      ∀ k, k ∈ mb ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkSfIndTcOpsMem_to_region ho)) h
  obtain ⟨hP5, hOwn5⟩ := sep_fixed_sameDom_replace_extCoreLocal
    (P := StLiveMem Hw stRaw rt pool envPtr ⋆
      ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ restW)
    (sfScratchOwned_extLocal hHeap.mheapExt.own_local kept3)
    (indRun_sixCells_det_e stRaw rt pool envPtr addrs.tcCtx pH pM pF)
    hDom45 hDom45b (by fperm hm4All) hm4Grp hm5Grp hOwn4
  have hPriv5 : StPrivOwn Hw stRaw m5 := by
    obtain ⟨mB, mK1, hu1, hd1, hB, hK1⟩ := sep_iff.mp (by fperm hm4Grp :
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
        ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
          cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
          cell64 (addrs.tcCtx + 24#64) pF) ⋆ Eq mRm4)) m4)
    obtain ⟨mf1, _, huk1, _, hf1, hreq1⟩ := sep_iff.mp hK1
    obtain ⟨mA, mK2, hu2, hd2, hA, hK2⟩ := sep_iff.mp (by fperm hm5Grp :
      ((lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
        ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
          cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
          cell64 (addrs.tcCtx + 24#64) pF) ⋆ Eq mRm4)) m5)
    obtain ⟨mf2, _, huk2, _, hf2, hreq2⟩ := sep_iff.mp hK2
    subst hreq1; subst hreq2
    have hfeq := indRun_sixCells_det_e stRaw rt pool envPtr addrs.tcCtx pH pM pF mf1 mf2 hf1 hf2
    subst hfeq
    have hkeq : mK1 = mK2 := huk1.symm.trans huk2
    subst hkeq
    exact hHeap.tcStateExt.stPrivOwn_local hDom45 hDom45b (by fperm hm4All)
      (sep_iff.mpr ⟨mB, mK1, hu1, hd1, hB, rfl⟩)
      (sep_iff.mpr ⟨mA, mK1, hu2, hd2, hA, rfl⟩) hPriv4
  let scrF := SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
    pW pI pC pS pT pD
  have hDen5 : sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
      (fun H => scrF H ⋆ ExtFrame)
      (fun H m => StPrivOwn H stRaw m ∧ SfScratchOwned ScratchOwn kept3 m)
      m5 envPtr lkenv := by
    have hCore5 : ((LkLiveHeapExtCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
        (StLiveMem Hw stRaw rt pool envPtr ⋆
         lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by dsimp only [restW] at hP5; fperm hP5
    have hScr1 : (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr Hw envPtr lkenv ⋆
         StLiveMem Hw stRaw rt pool envPtr ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by
      have t1 := sep_mono
        (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr Hw envPtr lkenv)
        (fun _ hc => ⟨eW, pW0, hc⟩) hCore5
      fperm t1
    have hScr2 := sep_mono
      (P' := fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
        lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m)
      (fun _ hc => ⟨pH, pM, pF, 0#32, 0#32, hc⟩) hScr1
    exact ⟨Hw, Fw, hLew, ⟨hPriv5, hOwn5⟩, by dsimp only [scrF, SfIndScratchFrameH]; fperm hScr2⟩
  have hDeclAt5 : SfIndDeclAt rt lps np tys m5 declPtr :=
    ⟨Hw, lkLiveHeapExtCore_to_inv (by fperm hP5),
     liveDeclIn_mono_on hLew (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl) hDecl0⟩
  have hRoM : SfIndOpsRoMatch ro pW pI pC pS pT pD := ⟨hW, hI, hC, hS, hT, hD⟩
  have hAddS := (hIndF stRaw ctxRaw opsRaw pW pI pC pS pT pD hRoM).ind_step_b
    hDen5 hDeclAt5 hNonNest hHook (hk5 m5 hm5Rm)
  refine hHeap.addInd_mono _ _ _ _ _ _ hAddS fun ⟨irc, ⟨⟩⟩ m6 ⟨⟨inE, Ri, hm6, hd6⟩, hRes6⟩ => ?_
  refine ⟨inE, Ri, hm6, ?_⟩
  by_cases hirc : irc = 0#32
  · subst hirc
    obtain ⟨lkenv', vd, okInd, ⟨H6, F6, hLe6, ⟨hPriv6, hOwn6⟩, hSep6⟩, hAdd, hDom, hWfb, hSh⟩ :=
      hRes6 rfl
    have hSep6' : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H6 envPtr lkenv' ⋆
        ((scrF H6 ⋆ ExtFrame) ⋆ F6)) m6 := by dsimp only [scrF]; fperm hSep6
    obtain ⟨mCore6, mRest6, hu6, hd6s, ⟨e6, p6, hCore6⟩, hEF6⟩ := sep_iff.mp hSep6'
    let opsM6 : Mem 64 → Prop :=
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx e6 p6
    let P6 : Mem 64 → Prop :=
      region opsRaw 56 ⋆ region ctxRaw 40 ⋆
      ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
      opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame
    have hFlat6 : (LkLiveHeapExtCore rt H6 ⋆ StLiveMem H6 stRaw rt pool envPtr ⋆ P6 ⋆ F6) m6 := by
      have t : ((LkLiveHeapExtCore rt H6 ⋆ opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv') ⋆
        ((scrF H6 ⋆ ExtFrame) ⋆ F6)) m6 := sep_iff.mpr ⟨mCore6, mRest6, hu6, hd6s, hCore6, hEF6⟩
      have t1 : ((fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
            lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
          (LkLiveHeapExtCore rt H6 ⋆ StLiveMem H6 stRaw rt pool envPtr ⋆
           lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
           ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
           opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F6)) m6 := by
        dsimp only [scrF, SfIndScratchFrameH] at t; fperm t
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      have t3 := sep_mono (P' := region opsRaw 56) (fun _ ho => lkSfIndTcOpsMem_to_region ho)
        (by fperm t2 : (lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆ _) m6)
      dsimp only [P6]; fperm t3
    have hDisj6 : SfScratchDisjFromTcState stRaw P6 kept3 := by
      intro bp hbp
      simp only [kept3, List.mem_cons] at hbp
      rcases hbp with rfl | rfl | rfl | hmem
      · exact Or.inr fun mP hP =>
          sep_mem_of_left (by
            dsimp only [P6] at hP
            fperm hP : (region opsRaw 56 ⋆ (region ctxRaw 40 ⋆
              ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
              opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame)) mP)
            (fun _ hr => region_mem_base (by decide) hr)
      · exact Or.inr fun mP hP =>
          sep_mem_of_left (by
            dsimp only [P6] at hP
            fperm hP : (region ctxRaw 40 ⋆ (region opsRaw 56 ⋆
              ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
              opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame)) mP)
            (fun _ hr => region_mem_base (by decide) hr)
      · exact Or.inl rfl
      · rcases hKeptIn bp hmem with hOp | hExt
        · exact Or.inr fun mP hP => by
            rw [hOp]
            exact sep_mem_of_left (by
              dsimp only [P6, opsM6] at hP; unfold lkAddDeclTcOpsMem at hP
              fperm hP : (cell64 opsPtr addrs.checkFn ⋆
                (cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
                 cell64 (opsPtr + 16#64) addrs.isPropFn ⋆
                 cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
                 cell64 (opsPtr + 32#64) addrs.addIndFn ⋆
                 cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
                 cell (t := i32) (opsPtr + 48#64) e6 ⋆
                 cell (t := i32) (opsPtr + 52#64) p6 ⋆
                 region opsRaw 56 ⋆ region ctxRaw 40 ⋆
                 ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
                 lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame)) mP) (fun _ => cell64_mem_base)
        · exact Or.inr fun mP hP =>
            sep_mem_of_left (by
              dsimp only [P6] at hP
              fperm hP : (ExtFrame ⋆ (region opsRaw 56 ⋆ region ctxRaw 40 ⋆
                ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
                opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv')) mP) hExt
    refine hHeap.tcStateExt.stDest_mono _ _ _ _ _ _
      (hHeap.tcStateExt.stDest_pres_ext hFlat6 hPriv6 hOwn6 hDisj6 hd6)
      fun () m7 ⟨h7, H7, F7, hLe67, hm7, hOwn7⟩ => ?_
    have hOwnOp7 : ScratchOwn 56#64 opsRaw m7 := hOwn7 (56#64, opsRaw) List.mem_cons_self
    have hOwnK7 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: (216#64, stRaw) :: kept) m7 :=
      fun bp hbp => hOwn7 bp (List.mem_cons_of_mem _ hbp)
    have hm7' : (LkLiveHeapExtCore rt H7 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        (region stRaw 216 ⋆ region ctxRaw 40 ⋆ ScratchPad 216#64 stRaw ⋆
         ScratchPad 40#64 ctxRaw ⋆ opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆
         ExtFrame ⋆ F7)) m7 := by dsimp only [P6] at hm7; fperm hm7
    refine hHeap.mheapExt.free_mono _ _ _ _ _ _
      (hHeap.mheapExt.free_pres (sz := 56#64) (by decide) hop hm7' hOwnOp7 hOwnK7
        (fun bp hbp => (hNeOp bp hbp).symm) h7)
      fun () m8 ⟨h8, hm8, hOwn8⟩ => ?_
    have hOwnCx8 : ScratchOwn 40#64 ctxRaw m8 := hOwn8 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK8 : SfScratchOwned ScratchOwn ((216#64, stRaw) :: kept) m8 :=
      fun bp hbp => hOwn8 bp (List.mem_cons_of_mem _ hbp)
    have hm8' : (LkLiveHeapExtCore rt H7 ⋆ region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆
         opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F7)) m8 := by fperm hm8
    refine hHeap.mheapExt.free_mono _ _ _ _ _ _
      (hHeap.mheapExt.free_pres (sz := 40#64) (by decide) hcx hm8' hOwnCx8 hOwnK8
        (fun bp hbp => (hNeCx bp hbp).symm) h8)
      fun () m9 ⟨h9, hm9, hOwn9⟩ => ?_
    have hOwnSt9 : ScratchOwn 216#64 stRaw m9 := hOwn9 (216#64, stRaw) List.mem_cons_self
    have hOwnK9 : SfScratchOwned ScratchOwn kept m9 :=
      fun bp hbp => hOwn9 bp (List.mem_cons_of_mem _ hbp)
    have hm9' : (LkLiveHeapExtCore rt H7 ⋆ region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆
        (opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F7)) m9 := by fperm hm9
    refine hHeap.mheapExt.free_mono _ _ _ _ _ _
      (hHeap.mheapExt.free_pres (sz := 216#64) (by decide) hst hm9' hOwnSt9 hOwnK9
        (fun bp hbp => (hNeSt bp hbp).symm) h9)
      fun () m10 ⟨h10, hm10, hOwn10⟩ => ?_
    have hD10 : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) m10 envPtr lkenv' := by
      have t0 : (lkEnvLiveMem H6 envPtr lkenv' ⋆
          (LkLiveHeapExtCore rt H7 ⋆ opsM6 ⋆ ExtFrame ⋆ F7)) m10 := by fperm hm10
      have t1 := sep_mono (P' := lkEnvLiveMem H7 envPtr lkenv')
        (fun _ h => lkEnvLiveMem_mono hLe67 h) t0
      have t2 : ((LkLiveHeapExtCore rt H7 ⋆ opsM6 ⋆ lkEnvLiveMem H7 envPtr lkenv') ⋆
        (ExtFrame ⋆ F7)) m10 := by fperm t1
      have t3 := sep_mono
        (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H7 envPtr lkenv')
        (fun _ hc => ⟨e6, p6, hc⟩) t2
      exact ⟨H7, F7, hLe6.trans hLe67.to_on, hOwn10, by fperm t3⟩
    have hfin0 : lkSfResolveIndErr 0#32 inE = 0#32 :=
      (lkSfResolveIndErr_eq_zero_iff 0#32 inE).mpr rfl
    dsimp only at h10 ⊢; rw [hfin0] at h10 ⊢
    refine sfWriteOptU32_mono_e (fun m11 ⟨hq, hD11⟩ =>
        ⟨hq, fun _ => ⟨lkenv', vd, okInd, hD11, hAdd, hDom, hWfb, hSh⟩⟩)
      (sfWriteOptU32_preserves_sfOpsDenEnvFramed_ext
        (sfScratchOwned_extLocal hHeap.mheapExt.own_local kept) hD10 h10)
  · have hfinNe : lkSfResolveIndErr irc inE ≠ 0#32 := lkSfResolveIndErr_ne_zero hirc
    refine hHeap.tcStateExt.stDest_mono _ _ _ _ _ _ hd6 fun () _ h7 =>
      hHeap.mheapExt.free_mono _ _ _ _ _ _ h7 fun () _ h8 =>
        hHeap.mheapExt.free_mono _ _ _ _ _ _ h8 fun () _ h9 =>
          hHeap.mheapExt.free_mono _ _ _ _ _ _ h9 fun () m10 h10 =>
            hErr (lkSfResolveIndErr irc inE) m10 hfinNe h10

/-- **Freeing-Safe Phase-1 `inductDecl` Payload Theorem (`addDeclPayloadB_induct_phase1_ext`,
ZERO `SfTcStateFrameOk`!)**: instantiates `Env.DeclCicBridge.AddDeclPayloadB false bud` on
`sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt)` directly from freeing-safe `LkIndHeapExtFaithful`
and `AddIndFaithfulB`! -/
theorem addDeclPayloadB_induct_phase1_ext {rt : BitVec 64} {bud : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StLiveMem StPrivOwn pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H m => StPrivOwn H stRaw m ∧
            SfScratchOwned ScratchOwn
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) :
    AddDeclPayloadB false bud Γext Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys isU) m := by
  obtain ⟨_, hns, htag, _, _⟩ := liveDeclIn_induct_layout hinv hdecl
  refine ⟨hns, htag,
    fun indFn Ri hmi => (sfOpsDenEnvFramed_ops_slot hEnv hmi).2.2.2.2.1 rfl,
    fun tcCtx oldE R1 hm1 =>
      (sfOpsDenEnvFramed_ops_slot hEnv (by rw [sep_assoc] at hm1; exact hm1)).2.2.2.2.2 rfl,
    fun mR mw oldE hm hmw => sfOpsDenEnvFramed_ext_err_replace
      (sfScratchOwned_extLocal hHeap.mheapExt.own_local kept) hEnv hm hmw,
    fun {mw} {Q} hDenW hisU hPsi => ?_⟩
  refine hHeap.psi_refines_adAddInd (fun hSpec => ?_) hPsi
  have hS := lkSfAdAddInductiveSpec_phase1_soundB_ext hKeptIn (hdecl0 hisU) hRootDecl hNonNest
    hHook hHeap hIndF hDenW hSpec
  exact lkSfAdAddInductiveSpec_mono_e hHeap.mheapExt.mal_mono hHeap.mheapExt.free_mono
    hHeap.tcStateExt.stInit_mono
    (lkSfAdAddInductiveRunSpec_mono_e hHeap.tcStateExt.stDest_mono hHeap.mheapExt.free_mono
      hHeap.addInd_mono)
    _ mw _ _ _ _ hS fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hres⟩ => ⟨hq, fun hrc _ => Or.inl (hres hrc)⟩

/-- Direct 19-rule `AddDeclPayloadCastB` specialization of `addDeclPayloadB_induct_phase1_ext`! -/
theorem addDeclPayloadCastB_of_induct_phase1_ext {rt : BitVec 64} {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StLiveMem StPrivOwn pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub S_addInd
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H m => StPrivOwn H stRaw m ∧
            SfScratchOwned ScratchOwn
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) :
    AddDeclPayloadCastB budSub Γext Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys isU) m :=
  addDeclPayloadCastB_of_induct_phase1 hΨm
    (addDeclPayloadB_induct_phase1_ext hKeptIn hinv hEnv hdecl hdecl0 hRootDecl hNonNest
      hHook hHeap hIndF)

/-- **Compiled `lk_env_add_decl.body` Freeing-Safe Phase-1 `inductDecl` Soundness Corollary**
(19-rule `DeclAddOutcomeCastB`, ZERO `SfTcStateFrameOk`!): plugs
`addDeclPayloadCastB_of_induct_phase1_ext` directly into `addDeclStep_castB_sound`! -/
theorem lk_env_add_decl_induct_phase1_ext_sound_bounded {rt : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.inductDecl lps np tys isU))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) env lkenv lps)
      addrs (Ψ ro) lkenv envPtr)
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StLiveMem StPrivOwn pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub S_addInd
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H m => StPrivOwn H stRaw m ∧
            SfScratchOwned ScratchOwn
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned ScratchOwn kept) m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  addDeclStep_castB_sound hΨm hcs htr hal hpol
    ⟨⟨okVal, hLvlB, htc⟩, addDeclPayloadCastB_of_induct_phase1_ext hΨm hKeptIn hinv hEnv hdecl
      hdecl0 hRootDecl hNonNest hHook hHeap hIndF⟩
    hEnv hPre

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAddIndWrapperFns
#assert_std3 sfAddIndWrapperFns_length
#assert_std3 sfAddIndLayer3a_length
#assert_std3 sfAddIndLayer3a_sub_lkSfFullMod
#assert_std3 sfAddIndLayer3a_sub_lkSfFullSwarMod
#assert_std3 sfAddIndWrapperFns_sub_fullMods
#assert_std3 sfAddIndKeyFns_mem_fullMods
#assert_std3 sfAddIndWrapperFns_nodup
#assert_std3 sfAddIndLayer3a_nodup
#assert_std3 lkSfIndLayerMod_checkAcyclicTrie_snap
#assert_std3 sfAddIndWrapperFns_zero_shadowing
#assert_std3 sfAddIndLayer3a_zero_shadowing
#assert_std3 LkLiveHeapExtCore
#assert_std3 lkLiveHeapExtCore_to_core
#assert_std3 lkLiveHeapExtCore_to_inv
#assert_std3 lkTwoZoneExt_to_liveHeapExtCore
#assert_std3 lkConcreteHeapDenExt
#assert_std3 sfLiveEnvCore_ext_to_std
#assert_std3 sfOpsDenEnvFramed_ext_to_std
#assert_std3 sfOpsDenEnvFramedH
#assert_std3 sfOpsLkHeapDenFramedH
#assert_std3 SfIndScratchFrameH
#assert_std3 SfHeapExtCoreLocal
#assert_std3 sfHeapExtCoreLocal_of_coreLocal
#assert_std3 sfScratchOwned_extLocal
#assert_std3 sep_sameDom_replace_extCoreLocal
#assert_std3 sep_fixed_sameDom_replace_extCoreLocal
#assert_std3 sfOpsDenEnvFramed_ext_err_replace
#assert_std3 sfWriteOptU32_preserves_sfOpsDenEnvFramed_ext
#assert_std3 SfMHeapExtFrameOk
#assert_std3 sfMHeapExtFrameOk_real
#assert_std3 sfCell64_agree
#assert_std3 sfCell32_agree
#assert_std3 sfLiveExtCore_free_raw
#assert_std3 lkHeapObjsMem_obj_mem
#assert_std3 lkHeapObjsMem_mpz_mem
#assert_std3 SfScratchDisjFromTcState
#assert_std3 SfTcStateExtFrameOk
#assert_std3 LkIndHeapExtFaithful
#assert_std3 lkSfAdAddInductiveSpec_phase1_soundB_ext
#assert_std3 addDeclPayloadB_induct_phase1_ext
#assert_std3 addDeclPayloadCastB_of_induct_phase1_ext
#assert_std3 lk_env_add_decl_induct_phase1_ext_sound_bounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
