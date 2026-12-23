/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# General Compiled-C0 `lk_sc_expr_deps_clean` for Inductive Blocks (`blk ≠ 0`)
(`SingleFile/UnivV2CapstoneWireInd2EnvCleanExpr`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`100%` `#assert_std3`) completion of `[P0-4]`:
Generalizes `lk_sc_expr_deps_clean` to arbitrary non-null `LkCleanBlock *blk` (`SfCleanBlkAt`),
covering ALL 12 `LkExpr` constructors, arbitrary `LkLevel`s, and arbitrary power-of-2 `LkEnv`
tables.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanExpr

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
  hiding sfCanonΓL1_has_obj_tag sfCanonΓL1_has_ctor_get
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExpr
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpClean
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2EnvCleanExpr leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem list_sub_filt_cc {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

private theorem scCore_sub_rtCoreEnv {core decl fl ax ck : List Fn}
    (hCore : List.Sublist core lkCoreFullMod.fns)
    (hDecl : List.Sublist decl lkDecl_fns)
    (hFl : List.Sublist fl lkStd3CleanFlags_fns)
    (hAx : List.Sublist ax lkStd3CleanAxiom_fns)
    (hCk : List.Sublist ck lkStd3CleanCheck_fns) :
    List.Sublist ((core ++ decl) ++ ((fl ++ ax) ++ ck)) lkSfRtCoreEnv_fns := by
  have hSc : List.Sublist ((fl ++ ax) ++ ck) lkStd3CleanCache_fns := by
    dsimp only [lkStd3CleanCache_fns]; exact (hFl.append hAx).append hCk
  have hPre : List.Sublist (core ++ decl)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    ((hCore.append hDecl).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hPre.append hSc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

private theorem list_exists_snoc_cc {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨ys, z, hz⟩ := list_exists_snoc_cc (xs := y :: tl) (by simp)
    ⟨x :: ys, z, by simp [hz]⟩

private theorem bv64_sub1_toNat_cc {x : BitVec 64} (h : 0 < x.toNat) :
    (x - (1 : BitVec 64)).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show ((1 : BitVec 64)).toNat = 1 from rfl]; omega)),
    show ((1 : BitVec 64)).toNat = 1 from rfl]

private def sfScExprStkWordsOk (fs : List (BitVec 64 × LkExpr × BitVec 64))
    (ws : List (BitVec 64)) : Prop :=
  ∃ hlen : 2 * fs.length ≤ ws.length,
    ∀ i (hi : i < fs.length),
      ws[2 * i]'(by omega) = (fs[i]'hi).1 ∧
      ws[2 * i + 1]'(by omega) = (fs[i]'hi).2.2

private def sfScExprMeasure (fs : List (BitVec 64 × LkExpr × BitVec 64)) : Nat :=
  sfExprStkMeasure (fs.map fun f => (f.1, f.2.1, (f.2.2 &&& 1#64) != 0#64))

private theorem sfScExprMeasure_append (xs ys : List (BitVec 64 × LkExpr × BitVec 64)) :
    sfScExprMeasure (xs ++ ys) = sfScExprMeasure xs + sfScExprMeasure ys := by
  simp only [sfScExprMeasure, List.map_append, sfExprStkMeasure_append]

private theorem sfScExprStkWordsOk_pop {fs' : List (BitVec 64 × LkExpr × BitVec 64)}
    {cur td : BitVec 64} {ex : LkExpr} {ws : List (BitVec 64)}
    (h : sfScExprStkWordsOk (fs' ++ [(cur, ex, td)]) ws) :
    ∃ hlen : 2 * fs'.length + 1 < ws.length,
      ws[2 * fs'.length]'(by omega) = cur ∧
      ws[2 * fs'.length + 1]'hlen = td ∧ sfScExprStkWordsOk fs' ws := by
  rcases h with ⟨hlen, hall⟩
  simp only [List.length_append, List.length_singleton] at hlen
  have hlast := hall fs'.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at hlast
  refine ⟨by omega, hlast.1, hlast.2, by omega, fun i hi => ?_⟩
  have hi' := hall i (by simp; omega)
  simp only [List.getElem_append_left hi] at hi'; exact hi'

private theorem sfScExprStkWordsOk_push {fs : List (BitVec 64 × LkExpr × BitVec 64)}
    {p td : BitVec 64} {ex : LkExpr} {ws : List (BitVec 64)}
    (h : sfScExprStkWordsOk fs ws) (hfit : 2 * fs.length + 1 < ws.length) :
    sfScExprStkWordsOk (fs ++ [(p, ex, td)])
      ((ws.set (2 * fs.length) p).set (2 * fs.length + 1) td) := by
  rcases h with ⟨hlen, hall⟩
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hie : i = fs.length
  · subst hie
    simp [List.getElem_append_right (Nat.le_refl _),
      List.getElem_set_self, List.getElem_set_ne (by omega : 2 * fs.length + 1 ≠ 2 * fs.length)]
  · have hilt : i < fs.length := by omega
    have hi' := hall i hilt
    simp only [List.getElem_append_left hilt,
      List.getElem_set_ne (by omega : 2 * fs.length + 1 ≠ 2 * i),
      List.getElem_set_ne (by omega : 2 * fs.length ≠ 2 * i),
      List.getElem_set_ne (by omega : 2 * fs.length + 1 ≠ 2 * i + 1),
      List.getElem_set_ne (by omega : 2 * fs.length ≠ 2 * i + 1)]
    exact hi'

private theorem sfScExprStkWordsOk_of_take {fs : List (BitVec 64 × LkExpr × BitVec 64)}
    {ws ws' : List (BitVec 64)} {n : Nat}
    (h : sfScExprStkWordsOk fs ws) (hn : 2 * fs.length ≤ n) (hle : n ≤ ws.length)
    (hle' : n ≤ ws'.length) (htake : ws'.take n = ws.take n) :
    sfScExprStkWordsOk fs ws' := by
  rcases h with ⟨_, hall⟩
  refine ⟨by omega, fun i hi => ?_⟩
  have hget : ∀ k (hk : k < n), ws'[k]'(by omega) = ws[k]'(by omega) := fun k hk => by
    have h0 := congrArg (fun xs => xs[k]?) htake
    simp only [List.getElem?_take_of_lt hk,
      List.getElem?_eq_getElem (by omega : k < ws'.length),
      List.getElem?_eq_getElem (by omega : k < ws.length)] at h0
    exact Option.some.inj h0
  rw [hget (2 * i) (by omega), hget (2 * i + 1) (by omega)]; exact hall i hi

private def sfScExprLoopInv (rt vis : BitVec 64) (H : LkHeapMap)
    (regs0 : List RegionEntry) (liveBase : AllocMap) (Extra : Mem 64 → Prop) (mR : Mem 64)
    (st : List (BitVec 64 × LkExpr × BitVec 64) × BitVec 64 × BitVec 64 × BitVec 64)
    (mL : Mem 64) : Prop :=
  let (fs, cap, stk, sp) := st
  ∃ (regs : List RegionEntry) (sCap : Nat) (ws : List (BitVec 64))
    (visE visCap visLen : BitVec 64) (visEs : List (BitVec 64 × BitVec 64 × BitVec 64))
    (visAC : Nat),
    SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ 64 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    ws.length = 2 * cap.toNat ∧ 16 * cap.toNat ≤ sCap ∧ sCap ≤ 2 ^ 64 ∧
    sp.toNat = fs.length ∧ fs.length ≤ cap.toNat ∧ sfScExprStkWordsOk fs ws ∧
    (∀ fr ∈ fs, LiveExprIn H fr.1 fr.2.1) ∧
    sfHmapLive visE visAC liveBase stk = none ∧
    SfVisOk liveBase visE visCap visLen visEs visAC ∧
    (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
     array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
     lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
     Extra ⋆ Eq mR) mL

/-- Cleanup WP for `lk_sc_expr_deps_clean` break (`free(stk); hmap_destroy(vis); free(vis)`). -/
private theorem sfScExpr_break_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt vis cap stk : BitVec 64} {ok : BitVec 32} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {mCap sCap visAC : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {mR m : Mem 64}
    (hDest : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hgeom : SameRegionsGeom regs0 regs) (hvis0 : vis ≠ 0#64) (hm32 : 32 ≤ mCap)
    (hmCapFit : mCap ≤ 2 ^ 64) (hvisNone0 : live0 vis = none) (hstk0 : stk ≠ 0#64)
    (hcapLe : cap.toNat ≤ 0x01000000) (hwsLen : ws.length = 2 * cap.toNat)
    (hsCapLe : 16 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^ 64)
    (hstkNone : sfHmapLive visE visAC (AllocMap.insert live0 vis mCap) stk = none)
    (hVOk : SfVisOk (AllocMap.insert live0 vis mCap) visE visCap visLen visEs visAC)
    (hm : (MultiHeapInv rt regs
      (AllocMap.insert (sfHmapLive visE visAC (AllocMap.insert live0 vis mCap)) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      region (vis + 32#64) (mCap - 32) ⋆ Eq mR) m)
    (hQ : ∀ rc regs' m', SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' →
      Q (rc, ()) m') :
    wp Γ Q X (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var stk, ()) fun _ =>
      .call "lk_hmap_destroy" (as := [i64, i64]) (bs := []) (.var rt, .var vis, ()) fun _ =>
        .call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var vis, ()) fun _ =>
          .ret (.var ok, ())) m := by
  let liveBase := AllocMap.insert live0 vis mCap
  have hStkReg : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      region stk sCap ⋆
      (lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
       region (vis + 32#64) (mCap - 32) ⋆ Eq mR)) m := by
    have hA : (array64 stk ws ⋆
        (region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR)) m := by fperm hm
    have hR := sep_mono (P' := region stk (16 * cap.toNat))
      (fun _ ha => by
        have hr := array64_to_region (by rw [hwsLen]; omega) ha
        rwa [hwsLen, show 8 * (2 * cap.toNat) = 16 * cap.toNat by omega] at hr) hA
    have hR' : ((region stk (16 * cap.toNat) ⋆
        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat)) ⋆
        (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR)) m := by fperm hR
    rw [region_merge_eq (a := stk) (n1 := 16 * cap.toNat) (n2 := sCap - 16 * cap.toNat)
      (n := sCap) (by omega) hsCapFit] at hR'
    fperm hR'
  have hErStk : AllocMap.erase (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) stk =
      sfHmapLive visE visAC liveBase := by
    funext q; by_cases hq : q = stk
    · subst hq; rw [AllocMap.erase_self, hstkNone]
    · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap,
    lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      region (vis + 32#64) (mCap - 32) ⋆ Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨sCap, AllocMap.insert_self _ _ _, hStkReg, fun regs1 m1 hg1 hm1 => ?_⟩
  rw [hErStk] at hm1
  apply wp_call_of_spec; apply hDest; dsimp only [vals, Arg.val]
  refine sfVis_destroy_step hVOk (by fperm hm1) fun regs2 m2 hg2 hm2 => ?_
  have hm2Vis : (MultiHeapInv rt regs2 liveBase ⋆ region vis mCap ⋆ Eq mR) m2 := by
    have h4 : (array64 vis [0#64, 0#64, 0#64, 0#64] ⋆
        (region (vis + 32#64) (mCap - 32) ⋆ MultiHeapInv rt regs2 liveBase ⋆ Eq mR)) m2 := by
      simp only [array64, sep_emp, BitVec.add_assoc]; unfold lkHmapHdrMem at hm2; fperm hm2
    have hR32 := sep_mono (P' := region vis 32) (fun _ ha => array64_to_region (by simp) ha) h4
    have hR32' : ((region vis 32 ⋆ region (vis + 32#64) (mCap - 32)) ⋆
        (MultiHeapInv rt regs2 liveBase ⋆ Eq mR)) m2 := by fperm hR32
    rw [region_merge_eq (a := vis) (n1 := 32) (n2 := mCap - 32) (n := mCap)
      (by omega) hmCapFit] at hR32'
    fperm hR32'
  have hErVis : AllocMap.erase liveBase vis = live0 := by
    funext q; by_cases hq : q = vis
    · subst hq; dsimp only [liveBase]; rw [AllocMap.erase_self, hvisNone0]
    · dsimp only [liveBase]; rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs2, liveBase, Eq mR, ?_⟩
  rw [ite_eq_right hvis0]
  refine ⟨mCap, AllocMap.insert_self _ _ _, hm2Vis, fun regs3 m3 hg3 hm3 => ?_⟩
  rw [hErVis] at hm3
  c0_hsteps
  exact hQ ok regs3 m3 (sf_geom_trans (sf_geom_trans (sf_geom_trans hgeom hg1) hg2) hg3) hm3

private theorem td_post_bits (depth : BitVec 64) :
    (((depth <<< (1 : Nat)) ||| 1#64) &&& 1#64 != 0#64) = true ∧
    ((depth <<< (1 : Nat)) &&& 1#64 != 0#64) = false ∧
    (((depth + 1#64) <<< (1 : Nat)) &&& 1#64 != 0#64) = false := by
  refine ⟨?_, ?_, ?_⟩
  · refine bne_iff_ne.mpr fun h => ?_
    have h0 := congrArg (·.getLsbD 0) h; simp at h0
  · refine Bool.eq_false_iff.mpr fun h => ?_
    have hne := bne_iff_ne.mp h
    apply hne; apply BitVec.eq_of_getLsbD_eq; intro i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i = 0
    · subst hi; rw [BitVec.getLsbD_shiftLeft]; simp
    · simp [hi]
  · refine Bool.eq_false_iff.mpr fun h => ?_
    have hne := bne_iff_ne.mp h
    apply hne; apply BitVec.eq_of_getLsbD_eq; intro i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i = 0
    · subst hi; rw [BitVec.getLsbD_shiftLeft]; simp
    · simp [hi]

private theorem sfScExpr_grow_arith {cap sp1 : BitVec 64} {n : Nat}
    (hcapPos : 64 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hsp1 : sp1.toNat = n) (hnLe : n ≤ cap.toNat) :
    (n + 4 ≤ cap.toNat → (cap.ult (sp1 + 4#64)) = false) ∧
    (¬ n + 4 ≤ cap.toNat → (cap.ult (sp1 + 4#64)) = true) ∧
    (cap <<< (1 : Nat)).toNat = 2 * cap.toNat ∧
    ((cap <<< (1 : Nat)).ule cap) = false ∧
    (2 * cap.toNat ≤ 0x01000000 → (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = false) ∧
    (¬ 2 * cap.toNat ≤ 0x01000000 →
      (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true) := by
  have hs4 : (sp1 + 4#64).toNat = n + 4 := by
    rw [BitVec.toNat_add, hsp1, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hnc : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨fun h => ?_, fun h => ?_, hnc, ?_, fun h => ?_, fun h => ?_⟩
  · unfold BitVec.ult; rw [hs4]; exact decide_eq_false (by omega)
  · unfold BitVec.ult; rw [hs4]; exact decide_eq_true (by omega)
  · unfold BitVec.ule; rw [hnc]; exact decide_eq_false (by omega)
  · unfold BitVec.ult; rw [hnc, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
    exact decide_eq_false (by omega)
  · unfold BitVec.ult; rw [hnc, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
    exact decide_eq_true (by omega)

-- Sub-`Expr` extractor for `lk_sc_expr_deps_clean_body`'s compound-push tail (after `PROJ`)
private def kLetC {ts : List Ty} (x : Tup Val ts) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kCallC {bs : List Ty} (x : Tup Val bs) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kJnzTC : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
private def kJnzEC : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
private def kGrpB0C {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i32] → Expr Val Cont [i32]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kGrpEC {ts : List Ty} (J : Cont ts) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kSkipStoreC : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipStoreC n (k (h ▸ ((0#64 : BitVec 64), ())))
    else .ret (.imm 0, ())
  | _ + 1, .store _ _ k => k
  | _ + 1, _ => .ret (.imm 0, ())
private def kSkipLoadC (v : BitVec 64) : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipLoadC v n (k (h ▸ ((0#64 : BitVec 64), ())))
    else .ret (.imm 0, ())
  | _ + 1, .load (t := t') _ k =>
    if h : t' = Ty.bits 64 then k (h ▸ v) else .ret (.imm 0, ())
  | _ + 1, _ => .ret (.imm 0, ())
private abbrev kFC (e : Expr Val Cont [i32]) := e |> kLetC (ts := [Ty.bool]) (false, ()) |> kJnzEC
private abbrev kTC (e : Expr Val Cont [i32]) := e |> kLetC (ts := [Ty.bool]) (true, ()) |> kJnzTC
private abbrev kL0C (e : Expr Val Cont [i32]) := e |> kLetC (ts := [Ty.bits 64]) (0#64, ())

private theorem sfSc_store_pair_step {stk sp v0 v1 : BitVec 64} {ws : List (BitVec 64)}
    {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsp : sp.toNat = idx) (hidx : 2 * idx + 1 < ws.length) (hfit : ws.length * 8 < 2 ^ 64)
    (hm : (array64 stk ws ⋆ R) m) :
    let a0 := stk + (sp <<< (1 : Nat)) * (8 : BitVec 64)
    let a1 := stk + ((sp <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)
    storeOk m i64 a0 ∧
    storeOk (storeMem m i64 a0 v0) i64 a1 ∧
    (array64 stk ((ws.set (2 * idx) v0).set (2 * idx + 1) v1) ⋆ R)
      (storeMem (storeMem m i64 a0 v0) i64 a1 v1) := by
  have hsh0 : BitVec.ofNat 64 (8 * (2 * idx)) = (sp <<< (1 : Nat)) * (8 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
      hsp, show ((8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hsh1 : BitVec.ofNat 64 (8 * (2 * idx + 1)) =
      ((sp <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show 2 ^ 1 = 2 from rfl, hsp, show ((1 : BitVec 64)).toNat = 1 from rfl,
      show ((8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨hs0, hm1⟩ := store_array64 (i := 2 * idx) v0 (by omega) hm
  rw [hsh0] at hs0 hm1
  obtain ⟨hs1, hm2⟩ := store_array64 (i := 2 * idx + 1) v1 (by simp; omega) hm1
  rw [hsh1] at hs1 hm2
  exact ⟨hs0, hs1, hm2⟩

private def sfScTagMatch (ex : LkExpr) (tag : BitVec 32) : Prop :=
  match ex with
  | .app _ _ => tag = 5#32
  | .lam _ _ _ _ => tag = 6#32
  | .forallE _ _ _ _ => tag = 7#32
  | .letE _ _ _ _ _ => tag = 8#32
  | .mdata _ _ => tag = 10#32
  | .proj _ _ _ => tag = 11#32
  | _ => False

private def sfScCompPushExpr (rt pool env e lparams blk vis : BitVec 64)
    (Jbrk : Cont [i64, i64, i64, i32]) (L : Cont [i64, i64, i64])
    (cap stk sp cur td : BitVec 64) (tag : BitVec 32) : Expr Val Cont [i32] :=
  lk_sc_expr_deps_clean_body Val Cont (rt, pool, env, e, lparams, blk, ())
  |> kFC |> kFC |> kFC |> kL0C |> kFC
  |> kCallC (bs := [i64]) (vis, ()) |> kFC
  |> kCallC (bs := []) ()
  |> kL0C |> kCallC (bs := [i64]) (0#64, ()) |> kFC
  |> kSkipStoreC 3 |> kSkipStoreC 3
  |> kGrpEC Jbrk |> kGrpB0C L (cap, stk, sp, ())
  |> kTC
  |> kLetC (ts := [Ty.bits 64]) (sp - (1 : BitVec 64), ())
  |> kSkipLoadC cur 4 |> kSkipLoadC td 5
  |> kL0C |> kLetC (ts := [Ty.bits 64]) (td >>> (1 : Nat), ())
  |> kFC |> kFC |> kL0C |> kFC
  |> kCallC (bs := [i64]) (0#64, ()) |> kFC
  |> kGrpB0C (ts := []) (fun _ _ => True) ()
  |> kCallC (bs := [i32]) (tag, ())
  |> kFC |> kFC |> kFC |> kFC |> kFC |> kFC |> kFC
  |> kGrpB0C (ts := [i32]) (fun _ _ => True) (1#32, ())

private theorem sfScExpr_comp_afterGrow_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool env e lparams blk vis cap stk sp cur td : BitVec 64} {tag : BitVec 32}
    {H : LkHeapMap} {ex : LkExpr} {fs' : List (BitVec 64 × LkExpr × BitVec 64)}
    {regs0 : List RegionEntry} {live0 liveBase : AllocMap}
    {Extra : Mem 64 → Prop} {mR : Mem 64}
    {vE1 vC1 vL1 : BitVec 64} {vEs1 : List (BitVec 64 × BitVec 64 × BitVec 64)} {vAC1 : Nat}
    {Jbrk : Cont [i64, i64, i64, i32]} {L : Cont [i64, i64, i64]}
    {capG stkG : BitVec 64} {sCapG : Nat} {wsG : List (BitVec 64)}
    {rgG : List RegionEntry} {mG : Mem 64}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hspSub : (sp - (1 : BitVec 64)).toNat = fs'.length)
    (htd0 : (td &&& 1#64) = 0#64) (hcurLive : LiveExprIn H cur ex)
    (hTagMatch : sfScTagMatch ex tag)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1)
    (hV1 : SfVisOk liveBase vE1 vC1 vL1 vEs1 vAC1)
    (hgG : SameRegionsGeom regs0 rgG) (hstkG : stkG ≠ 0#64)
    (hcpG : 64 ≤ capG.toNat) (hclG : capG.toNat ≤ 0x01000000)
    (hwlG : wsG.length = 2 * capG.toNat) (hscG : 16 * capG.toNat ≤ sCapG)
    (hsfG : sCapG ≤ 2 ^ 64) (hfit4 : fs'.length + 4 ≤ capG.toNat)
    (hwsOkG : sfScExprStkWordsOk fs' wsG)
    (hsnG : sfHmapLive vE1 vAC1 liveBase stkG = none)
    (hmG : (MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
      array64 stkG wsG ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
      Extra ⋆ Eq mR) mG)
    (hFail : ∀ (capF stkF spF : BitVec 64) (sCapF : Nat) (wsF : List (BitVec 64))
        (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        SameRegionsGeom regs0 rgF → stkF ≠ 0#64 → capF.toNat ≤ 0x01000000 →
        wsF.length = 2 * capF.toNat → 16 * capF.toNat ≤ sCapF → sCapF ≤ 2 ^ 64 →
        sfHmapLive vE' vAC' liveBase stkF = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stkF sCapF) ⋆
         array64 stkF wsF ⋆
         region (stkF + BitVec.ofNat 64 (16 * capF.toNat)) (sCapF - 16 * capF.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (capF, stkF, spF, 0#32, ()) mF)
    (hPush : ∀ (st' : List (BitVec 64 × LkExpr × BitVec 64) × BitVec 64 × BitVec 64 × BitVec 64)
        (ml' : Mem 64),
        sfScExprMeasure st'.1 < sfScExprMeasure (fs' ++ [(cur, ex, td)]) →
        sfScExprLoopInv rt vis H regs0 liveBase Extra mR st' ml' →
        L (st'.2.1, st'.2.2.1, st'.2.2.2, ()) ml') :
    wp Γ Q X
      (sfScCompPushExpr rt pool env e lparams blk vis Jbrk L cap stk sp cur td tag
        |> kCallC (bs := [i64]) (1#64, ()) |> kFC
        |> kGrpB0C (ts := [i64, i64, i32]) (fun _ _ => True) (capG, stkG, 1#32, ())) mG := by
  dsimp only [sfScCompPushExpr, kTC, kFC, kL0C, kLetC, kCallC, kJnzTC, kJnzEC, kGrpB0C, kGrpEC,
    kSkipStoreC, kSkipLoadC, lk_sc_expr_deps_clean_body, Blocks.get]
  have htdFalse : ((td &&& 1#64) != 0#64) = false := by rw [htd0]; rfl
  let depth := td >>> (1 : Nat)
  have hBits := td_post_bits depth
  let sp0 := sp - (1 : BitVec 64)
  let Rrest : Mem 64 → Prop :=
    MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
    region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
    lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆ Extra ⋆ Eq mR
  obtain ⟨hs0a, hs0b, hm2a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0)
    (v0 := cur) (v1 := (depth <<< (1 : Nat)) ||| 1#64) (ws := wsG) (idx := fs'.length)
    hspSub (by omega) (by omega) (by fperm hmG : (array64 stkG wsG ⋆ Rrest) mG)
  c0_hsteps_nogrp
  dsimp only [lift2, Arg.val]
  refine ⟨hs0a, ?_⟩
  c0_hsteps_nogrp
  dsimp only [lift2, Arg.val]
  refine ⟨hs0b, ?_⟩
  c0_hsteps_nogrp
  rintro ⟨_Jend, ⟨⟩⟩ ⟨hJend, _⟩; dsimp only [Blocks.get] at hJend
  let m2 := storeMem (storeMem mG i64 (stkG + (sp0 <<< (1 : Nat)) * (8 : BitVec 64)) cur) i64
    (stkG + ((sp0 <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64))
    ((depth <<< (1 : Nat)) ||| 1#64)
  change (array64 stkG ((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1)
    ((depth <<< (1 : Nat)) ||| 1#64)) ⋆ Rrest) m2 at hm2a
  let fs1 := fs' ++ [(cur, ex, (depth <<< (1 : Nat)) ||| 1#64)]
  let ws1 := (wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1)
    ((depth <<< (1 : Nat)) ||| 1#64)
  have hfs1Len : fs1.length = fs'.length + 1 := by simp [fs1]
  have hws1Len : ws1.length = 2 * capG.toNat := by simp [ws1, hwlG]
  have hws1Ok : sfScExprStkWordsOk fs1 ws1 := sfScExprStkWordsOk_push hwsOkG (by omega)
  have hsp1 : (sp0 + 1#64).toNat = fs'.length + 1 := by
    rw [BitVec.toNat_add, hspSub, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hsp2 : (sp0 + 1#64 + 1#64).toNat = fs'.length + 2 := by
    rw [BitVec.toNat_add, hsp1, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hsp3 : (sp0 + 1#64 + 1#64 + 1#64).toNat = fs'.length + 3 := by
    rw [BitVec.toNat_add, hsp2, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hsp4 : (sp0 + 1#64 + 1#64 + 1#64 + 1#64).toNat = fs'.length + 4 := by
    rw [BitVec.toNat_add, hsp3, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have mkInv : ∀ (wsX : List (BitVec 64)) (mX : Mem 64), (array64 stkG wsX ⋆ Rrest) mX →
      LkLiveHeapInv rt H mX := fun wsX mX hmX =>
    sfExpr_liveAt hFr hSub0 hV1 hsnG (R := array64 stkG wsX ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1)
      (by dsimp only [Rrest] at hmX; fperm hmX)
  have hinv2 : LkLiveHeapInv rt H m2 := mkInv ws1 m2 hm2a
  have hfs1Live : ∀ fr ∈ fs1, LiveExprIn H fr.1 fr.2.1 := fun fr hfr => by
    rcases List.mem_append.mp hfr with h | h
    · exact hfs'Live fr h
    · simp only [List.mem_singleton] at h; subst h; exact hcurLive
  have hEnd : ∀ spF mF, L (capG, stkG, spF, ()) mF → _Jend (spF, 1#32, ()) mF :=
    fun spF mF h => hJend (spF, 1#32, ()) mF (by c0_hsteps; exact h)
  clear hJend
  have hPush1 : ∀ (c0 : BitVec 64) (e0 : LkExpr) (td0 : BitVec 64),
      LiveExprIn H c0 e0 → ((td0 &&& 1#64) != 0#64) = false →
      sfExprTreeSize e0 < sfExprTreeSize ex →
      ∀ m3, (array64 stkG ((ws1.set (2 * fs1.length) c0).set (2 * fs1.length + 1) td0) ⋆ Rrest) m3 →
        _Jend (sp0 + 1#64 + 1#64, 1#32, ()) m3 := fun c0 e0 td0 he0 htd0F hszLt m3 hm3 =>
    hEnd _ m3 (hPush (fs1 ++ [(c0, e0, td0)], capG, stkG, sp0 + 1#64 + 1#64) m3 (by
      dsimp only [fs1]; simp only [sfScExprMeasure_append]
      unfold sfScExprMeasure; simp only [List.map_cons, List.map_nil, sfExprStkMeasure,
        hBits.1, htd0F, htdFalse, ↓reduceIte, Bool.false_eq_true]
      omega)
      ⟨rgG, sCapG, (ws1.set (2 * fs1.length) c0).set (2 * fs1.length + 1) td0,
        vE1, vC1, vL1, vEs1, vAC1, hgG, hstkG, hcpG, hclG, by simp [hws1Len], hscG, hsfG,
        by simp [hsp2, hfs1Len], by simp [hfs1Len]; omega,
        sfScExprStkWordsOk_push hws1Ok (by simp [hfs1Len, hws1Len]; omega),
        fun fr hfr => by
          rcases List.mem_append.mp hfr with h | h
          · exact hfs1Live fr h
          · simp only [List.mem_singleton] at h; subst h; exact he0,
        hsnG, hV1, by dsimp only [Rrest] at hm3; fperm hm3⟩)
  have hPush2 : ∀ (c0 c1 : BitVec 64) (e0 e1 : LkExpr) (td0 td1 : BitVec 64),
      LiveExprIn H c0 e0 → LiveExprIn H c1 e1 →
      ((td0 &&& 1#64) != 0#64) = false → ((td1 &&& 1#64) != 0#64) = false →
      sfExprTreeSize e0 + sfExprTreeSize e1 < sfExprTreeSize ex →
      ∀ m4, (array64 stkG ((((ws1.set (2 * fs1.length) c0).set (2 * fs1.length + 1) td0).set
        (2 * (fs1.length + 1)) c1).set (2 * (fs1.length + 1) + 1) td1) ⋆ Rrest) m4 →
        _Jend (sp0 + 1#64 + 1#64 + 1#64, 1#32, ()) m4 :=
    fun c0 c1 e0 e1 td0 td1 he0 he1 htd0F htd1F hszLt m4 hm4 =>
      let fs2 := fs1 ++ [(c0, e0, td0)]
      let ws2 := (ws1.set (2 * fs1.length) c0).set (2 * fs1.length + 1) td0
      have hws2Ok : sfScExprStkWordsOk fs2 ws2 := sfScExprStkWordsOk_push hws1Ok
        (by simp [hfs1Len, hws1Len]; omega)
      hEnd _ m4 (hPush (fs2 ++ [(c1, e1, td1)], capG, stkG, sp0 + 1#64 + 1#64 + 1#64) m4 (by
        dsimp only [fs2, fs1]; simp only [sfScExprMeasure_append]
        unfold sfScExprMeasure; simp only [List.map_cons, List.map_nil, sfExprStkMeasure,
          hBits.1, htd0F, htd1F, htdFalse, ↓reduceIte, Bool.false_eq_true]
        omega)
        ⟨rgG, sCapG, (ws2.set (2 * fs2.length) c1).set (2 * fs2.length + 1) td1,
          vE1, vC1, vL1, vEs1, vAC1, hgG, hstkG, hcpG, hclG, by simp [ws2, hws1Len],
          hscG, hsfG, by simp [hsp3, fs2, hfs1Len], by simp [fs2, hfs1Len]; omega,
          sfScExprStkWordsOk_push hws2Ok (by simp [fs2, ws2, hfs1Len, hws1Len]; omega),
          fun fr hfr => by
            rcases List.mem_append.mp hfr with h | h
            · rcases List.mem_append.mp h with h' | h'
              · exact hfs1Live fr h'
              · simp only [List.mem_singleton] at h'; subst h'; exact he0
            · simp only [List.mem_singleton] at h; subst h; exact he1,
          hsnG, hV1, by dsimp only [Rrest, fs2, ws2] at hm4 ⊢; simpa [hfs1Len] using (by fperm hm4 :
            (MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
             array64 stkG ((((ws1.set (2 * fs1.length) c0).set (2 * fs1.length + 1) td0).set
               (2 * (fs1.length + 1)) c1).set (2 * (fs1.length + 1) + 1) td1) ⋆
             region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
             lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
             Extra ⋆ Eq mR) m4)⟩)
  cases ex with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hTagMatch
  | app f a =>
    dsimp only [sfScTagMatch] at hTagMatch; subst hTagMatch
    rcases hcurLive with ⟨fp, ap, hcApp, hf, ha⟩
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv2 hcApp (i := 0) (by simp)
    c0_hsteps_nogrp
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨fp, R0, by simpa [m2, sp0, depth] using hR0, ?_⟩
    obtain ⟨hs1a, hs1b, hm3a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64)
      (v0 := fp) (v1 := depth <<< (1 : Nat)) (ws := ws1) (idx := fs1.length)
      (by rw [hsp1, hfs1Len]) (by omega) (by omega) hm2a
    dsimp only [Arg.val]; refine ⟨hs1a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
    refine ⟨hs1b, ?_⟩; c0_hsteps_nogrp
    have hinv3 := mkInv _ _ hm3a
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv3 hcApp (i := 1) (by simp)
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨ap, R1,
      by simpa [m2, sp0, depth, show 8 + 1 * 8 = 16 by decide, BitVec.add_assoc] using hR1, ?_⟩
    obtain ⟨hs2a, hs2b, hm4a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64 + 1#64)
      (v0 := ap) (v1 := depth <<< (1 : Nat))
      (ws := (ws1.set (2 * fs1.length) fp).set (2 * fs1.length + 1) (depth <<< (1 : Nat)))
      (idx := fs1.length + 1) (by rw [hsp2, hfs1Len]) (by simp [hws1Len, hfs1Len]; omega)
      (by simp [hws1Len]; omega) hm3a
    dsimp only [Arg.val]; refine ⟨hs2a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
    refine ⟨hs2b, ?_⟩; c0_hsteps_nogrp
    exact hPush2 fp ap f a (depth <<< (1 : Nat)) (depth <<< (1 : Nat)) hf ha
      hBits.2.1 hBits.2.1 (by simp [sfExprTreeSize]) _ hm4a
  | lam _ d b _ | forallE _ d b _ =>
    dsimp only [sfScTagMatch] at hTagMatch; subst hTagMatch
    have hCh : ∃ (dp bp : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 (cur + 16#64) dp ⋆ R1) m2 ∧
        (∀ mX, LkLiveHeapInv rt H mX → ∃ R2, (cell64 (cur + 24#64) bp ⋆ R2) mX) ∧
        LiveExprIn H dp d ∧ LiveExprIn H bp b := by
      rcases hcurLive with ⟨_, dp, bp, hc67, _, hd, hb⟩
      obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv2 hc67 (i := 1) (by simp)
      refine ⟨dp, bp, R1, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, fun mX hinvX => ?_,
        hd, hb⟩
      obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinvX hc67 (i := 2) (by simp)
      exact ⟨R2, by simpa [show 8 + 2 * 8 = 24 by decide] using hR2⟩
    obtain ⟨dp, bp, R1, hR1, hR2Fn, hd, hb⟩ := hCh
    c0_hsteps_nogrp
    rintro ⟨_J67e, ⟨⟩⟩ ⟨hJ67e, _⟩; dsimp only [Blocks.get] at hJ67e
    have h67End : ∀ spF mF, _Jend (spF, 1#32, ()) mF → _J67e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ67e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ67e
    c0_hsteps_nogrp
    rintro ⟨_J67, ⟨⟩⟩ ⟨hJ67, _⟩; dsimp only [Blocks.get] at hJ67
    have h67Body : _J67 () m2 := hJ67 () m2 (by
      clear hJ67
      c0_hsteps_nogrp
      · exact hFail capG stkG (sp0 + 1#64) sCapG ws1 rgG vE1 vC1 vL1 vEs1 vAC1 m2
          hgG hstkG hclG hws1Len hscG hsfG hsnG hV1 (by dsimp only [Rrest] at hm2a; fperm hm2a)
      · apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨dp, R1, by simpa [m2, sp0, depth, BitVec.add_assoc] using hR1, ?_⟩
        obtain ⟨hs1a, hs1b, hm3a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64)
          (v0 := dp) (v1 := depth <<< (1 : Nat)) (ws := ws1) (idx := fs1.length)
          (by rw [hsp1, hfs1Len]) (by omega) (by omega) hm2a
        dsimp only [Arg.val]; refine ⟨hs1a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
        refine ⟨hs1b, ?_⟩; c0_hsteps_nogrp
        obtain ⟨R2, hR2⟩ := hR2Fn _ (mkInv _ _ hm3a)
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨bp, R2, by simpa [m2, sp0, depth, BitVec.add_assoc] using hR2, ?_⟩
        obtain ⟨hs2a, hs2b, hm4a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64 + 1#64)
          (v0 := bp) (v1 := (depth + 1#64) <<< (1 : Nat))
          (ws := (ws1.set (2 * fs1.length) dp).set (2 * fs1.length + 1) (depth <<< (1 : Nat)))
          (idx := fs1.length + 1) (by rw [hsp2, hfs1Len]) (by simp [hws1Len, hfs1Len]; omega)
          (by simp [hws1Len]; omega) hm3a
        dsimp only [Arg.val]; refine ⟨hs2a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
        refine ⟨hs2b, ?_⟩; c0_hsteps_nogrp
        exact h67End _ _ (hPush2 dp bp d b (depth <<< (1 : Nat)) ((depth + 1#64) <<< (1 : Nat))
          hd hb hBits.2.1 hBits.2.2 (by simp [sfExprTreeSize]) _ hm4a))
    clear hJ67
    c0_hsteps_nogrp; try exact h67Body
  | letE _ ty v b _ =>
    dsimp only [sfScTagMatch] at hTagMatch; subst hTagMatch
    c0_hsteps_nogrp
    rintro ⟨_J67e, ⟨⟩⟩ ⟨hJ67e, _⟩; dsimp only [Blocks.get] at hJ67e
    have h67End : ∀ spF mF, _Jend (spF, 1#32, ()) mF → _J67e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ67e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ67e
    c0_hsteps_nogrp
    rintro ⟨_J67, ⟨⟩⟩ ⟨hJ67, _⟩; clear hJ67
    c0_hsteps_nogrp
    rintro ⟨_J8e, ⟨⟩⟩ ⟨hJ8e, _⟩; dsimp only [Blocks.get] at hJ8e
    have h8End : ∀ spF mF, _J67e (spF, 1#32, ()) mF → _J8e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ8e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ8e
    c0_hsteps_nogrp
    · exact hFail capG stkG (sp0 + 1#64) sCapG ws1 rgG vE1 vC1 vL1 vEs1 vAC1 m2
        hgG hstkG hclG hws1Len hscG hsfG hsnG hV1 (by dsimp only [Rrest] at hm2a; fperm hm2a)
    · rcases hcurLive with ⟨_, tp, vp, bp, hcLet, _, hty, hv, hb⟩
      obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv2 hcLet (i := 1) (by simp)
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ⟨tp, R1,
        by simpa [m2, sp0, depth, show 8 + 1 * 8 = 16 by decide, BitVec.add_assoc] using hR1, ?_⟩
      obtain ⟨hs1a, hs1b, hm3a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64)
        (v0 := tp) (v1 := depth <<< (1 : Nat)) (ws := ws1) (idx := fs1.length)
        (by rw [hsp1, hfs1Len]) (by omega) (by omega) hm2a
      dsimp only [Arg.val]; refine ⟨hs1a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
      refine ⟨hs1b, ?_⟩; c0_hsteps_nogrp
      let fs2 := fs1 ++ [(tp, ty, depth <<< (1 : Nat))]
      let ws2 := (ws1.set (2 * fs1.length) tp).set (2 * fs1.length + 1) (depth <<< (1 : Nat))
      have hws2Ok : sfScExprStkWordsOk fs2 ws2 := sfScExprStkWordsOk_push hws1Ok
        (by simp [hfs1Len, hws1Len]; omega)
      obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 (mkInv ws2 _ hm3a) hcLet (i := 2) (by simp)
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ⟨vp, R2,
        by simpa [m2, sp0, depth, show 8 + 2 * 8 = 24 by decide, BitVec.add_assoc] using hR2, ?_⟩
      obtain ⟨hs2a, hs2b, hm4a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64 + 1#64)
        (v0 := vp) (v1 := depth <<< (1 : Nat)) (ws := ws2) (idx := fs2.length)
        (by simp [hsp2, fs2, hfs1Len]) (by simp [fs2, ws2, hfs1Len, hws1Len]; omega)
        (by simp [ws2, hws1Len]; omega) hm3a
      dsimp only [Arg.val]; refine ⟨hs2a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
      refine ⟨hs2b, ?_⟩; c0_hsteps_nogrp
      let fs3 := fs2 ++ [(vp, v, depth <<< (1 : Nat))]
      let ws3 := (ws2.set (2 * fs2.length) vp).set (2 * fs2.length + 1) (depth <<< (1 : Nat))
      have hws3Ok : sfScExprStkWordsOk fs3 ws3 := sfScExprStkWordsOk_push hws2Ok
        (by simp [fs2, ws2, hfs1Len, hws1Len]; omega)
      obtain ⟨R3, hR3⟩ := liveCtor_field_cell64 (mkInv ws3 _ hm4a) hcLet (i := 3) (by simp)
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ⟨bp, R3,
        by simpa [m2, sp0, depth, show 8 + 3 * 8 = 32 by decide, BitVec.add_assoc] using hR3, ?_⟩
      obtain ⟨hs3a, hs3b, hm5a⟩ := sfSc_store_pair_step (stk := stkG)
        (sp := sp0 + 1#64 + 1#64 + 1#64) (v0 := bp) (v1 := (depth + 1#64) <<< (1 : Nat))
        (ws := ws3) (idx := fs3.length) (by simp [hsp3, fs3, fs2, hfs1Len])
        (by simp [fs3, fs2, ws3, ws2, hfs1Len, hws1Len]; omega)
        (by simp [ws3, ws2, hws1Len]; omega) hm4a
      dsimp only [Arg.val]; refine ⟨hs3a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
      refine ⟨hs3b, ?_⟩; c0_hsteps_nogrp
      exact h8End _ _ (h67End _ _ (hEnd _ _ (hPush (fs3 ++ [(bp, b, (depth + 1#64) <<< (1 : Nat))],
        capG, stkG, sp0 + 1#64 + 1#64 + 1#64 + 1#64) _ (by
          dsimp only [fs3, fs2, fs1]; simp only [sfScExprMeasure_append]
          unfold sfScExprMeasure; simp only [List.map_cons, List.map_nil, sfExprStkMeasure,
            sfExprTreeSize, hBits.1, hBits.2.1, hBits.2.2, htdFalse, ↓reduceIte,
            Bool.false_eq_true]
          omega)
        ⟨rgG, sCapG, (ws3.set (2 * fs3.length) bp).set (2 * fs3.length + 1)
            ((depth + 1#64) <<< (1 : Nat)), vE1, vC1, vL1, vEs1, vAC1,
          hgG, hstkG, hcpG, hclG, by simp [ws3, ws2, hws1Len], hscG, hsfG,
          by simp [hsp4, fs3, fs2, hfs1Len], by simp [fs3, fs2, hfs1Len]; omega,
          sfScExprStkWordsOk_push hws3Ok (by simp [fs3, fs2, ws3, ws2, hfs1Len, hws1Len]; omega),
          fun fr hfr => by
            rcases List.mem_append.mp hfr with h | h
            · rcases List.mem_append.mp h with h1 | h1
              · rcases List.mem_append.mp h1 with h2 | h2
                · exact hfs1Live fr h2
                · simp only [List.mem_singleton] at h2; subst h2; exact hty
              · simp only [List.mem_singleton] at h1; subst h1; exact hv
            · simp only [List.mem_singleton] at h; subst h; exact hb,
          hsnG, hV1, by
            dsimp only [Rrest, Arg.val, m2, sp0, depth] at hm5a ⊢
            rw [show (1 : BitVec 64).toNat % 64 = 1 from rfl]; fperm hm5a⟩)))
  | mdata _ e0 =>
    dsimp only [sfScTagMatch] at hTagMatch; subst hTagMatch
    rcases hcurLive with ⟨_, ep, hcMd, _, he0⟩
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv2 hcMd (i := 1) (by simp)
    c0_hsteps_nogrp
    rintro ⟨_J67e, ⟨⟩⟩ ⟨hJ67e, _⟩; dsimp only [Blocks.get] at hJ67e
    have h67End : ∀ spF mF, _Jend (spF, 1#32, ()) mF → _J67e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ67e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ67e
    c0_hsteps_nogrp; rintro ⟨_J67, ⟨⟩⟩ ⟨hJ67, _⟩; clear hJ67
    c0_hsteps_nogrp; rintro ⟨_J8e, ⟨⟩⟩ ⟨hJ8e, _⟩; dsimp only [Blocks.get] at hJ8e
    have h8End : ∀ spF mF, _J67e (spF, 1#32, ()) mF → _J8e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ8e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ8e
    c0_hsteps_nogrp; rintro ⟨_J10e, ⟨⟩⟩ ⟨hJ10e, _⟩; dsimp only [Blocks.get] at hJ10e
    have h10End : ∀ spF mF, _J8e (spF, 1#32, ()) mF → _J10e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ10e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ10e
    c0_hsteps_nogrp
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨ep, R1,
      by simpa [m2, sp0, depth, show 8 + 1 * 8 = 16 by decide, BitVec.add_assoc] using hR1, ?_⟩
    obtain ⟨hs1a, hs1b, hm3a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64)
      (v0 := ep) (v1 := depth <<< (1 : Nat)) (ws := ws1) (idx := fs1.length)
      (by rw [hsp1, hfs1Len]) (by omega) (by omega) hm2a
    dsimp only [Arg.val]; refine ⟨hs1a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
    refine ⟨hs1b, ?_⟩; c0_hsteps_nogrp
    exact h10End _ _ (h8End _ _ (h67End _ _
      (hPush1 ep e0 (depth <<< (1 : Nat)) he0 hBits.2.1 (by simp [sfExprTreeSize]) _ hm3a)))
  | proj _ _ e0 =>
    dsimp only [sfScTagMatch] at hTagMatch; subst hTagMatch
    rcases hcurLive with ⟨_, _, ep, hcPj, _, _, he0⟩
    obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinv2 hcPj (i := 2) (by simp)
    c0_hsteps_nogrp
    rintro ⟨_J67e, ⟨⟩⟩ ⟨hJ67e, _⟩; dsimp only [Blocks.get] at hJ67e
    have h67End : ∀ spF mF, _Jend (spF, 1#32, ()) mF → _J67e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ67e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ67e
    c0_hsteps_nogrp; rintro ⟨_J67, ⟨⟩⟩ ⟨hJ67, _⟩; clear hJ67
    c0_hsteps_nogrp; rintro ⟨_J8e, ⟨⟩⟩ ⟨hJ8e, _⟩; dsimp only [Blocks.get] at hJ8e
    have h8End : ∀ spF mF, _J67e (spF, 1#32, ()) mF → _J8e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ8e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ8e
    c0_hsteps_nogrp; rintro ⟨_J10e, ⟨⟩⟩ ⟨hJ10e, _⟩; dsimp only [Blocks.get] at hJ10e
    have h10End : ∀ spF mF, _J8e (spF, 1#32, ()) mF → _J10e (spF, 1#32, ()) mF :=
      fun spF mF h => hJ10e (spF, 1#32, ()) mF (by c0_hsteps_nogrp; exact h)
    clear hJ10e
    c0_hsteps_nogrp
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨ep, R2,
      by simpa [m2, sp0, depth, show 8 + 2 * 8 = 24 by decide, BitVec.add_assoc] using hR2, ?_⟩
    obtain ⟨hs1a, hs1b, hm3a⟩ := sfSc_store_pair_step (stk := stkG) (sp := sp0 + 1#64)
      (v0 := ep) (v1 := depth <<< (1 : Nat)) (ws := ws1) (idx := fs1.length)
      (by rw [hsp1, hfs1Len]) (by omega) (by omega) hm2a
    dsimp only [Arg.val]; refine ⟨hs1a, ?_⟩; c0_hsteps_nogrp; dsimp only [Arg.val]
    refine ⟨hs1b, ?_⟩; c0_hsteps_nogrp
    exact h10End _ _ (h8End _ _ (h67End _ _
      (hPush1 ep e0 (depth <<< (1 : Nat)) he0 hBits.2.1 (by simp [sfExprTreeSize]) _ hm3a)))

private theorem sfScExpr_comp_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool env e lparams blk vis cap stk sp cur td : BitVec 64} {tag : BitVec 32}
    {H : LkHeapMap} {ex : LkExpr} {fs' : List (BitVec 64 × LkExpr × BitVec 64)}
    {regs0 regs : List RegionEntry} {live0 liveBase : AllocMap}
    {Extra : Mem 64 → Prop} {mR mL : Mem 64} {sCap visAC : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {Jbrk : Cont [i64, i64, i64, i32]} {L : Cont [i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hgeom : SameRegionsGeom regs0 regs) (hstk : stk ≠ 0#64)
    (hcapPos : 64 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap)
    (hsCapFit : sCap ≤ 2 ^ 64) (hspSub : (sp - (1 : BitVec 64)).toNat = fs'.length)
    (hfs'Le : fs'.length ≤ cap.toNat) (hwsOk' : sfScExprStkWordsOk fs' ws)
    (htd0 : (td &&& 1#64) = 0#64) (hcurLive : LiveExprIn H cur ex)
    (hTagMatch : sfScTagMatch ex tag)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR) mL)
    (hFail : ∀ (capF stkF spF : BitVec 64) (sCapF : Nat) (wsF : List (BitVec 64))
        (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        SameRegionsGeom regs0 rgF → stkF ≠ 0#64 → capF.toNat ≤ 0x01000000 →
        wsF.length = 2 * capF.toNat → 16 * capF.toNat ≤ sCapF → sCapF ≤ 2 ^ 64 →
        sfHmapLive vE' vAC' liveBase stkF = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stkF sCapF) ⋆
         array64 stkF wsF ⋆
         region (stkF + BitVec.ofNat 64 (16 * capF.toNat)) (sCapF - 16 * capF.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (capF, stkF, spF, 0#32, ()) mF)
    (hPush : ∀ (st' : List (BitVec 64 × LkExpr × BitVec 64) × BitVec 64 × BitVec 64 × BitVec 64)
        (ml' : Mem 64),
        sfScExprMeasure st'.1 < sfScExprMeasure (fs' ++ [(cur, ex, td)]) →
        sfScExprLoopInv rt vis H regs0 liveBase Extra mR st' ml' →
        L (st'.2.1, st'.2.2.1, st'.2.2.2, ()) ml') :
    wp Γ Q X (sfScCompPushExpr rt pool env e lparams blk vis Jbrk L cap stk sp cur td tag) mL := by
  dsimp only [sfScCompPushExpr, kTC, kFC, kL0C, kLetC, kCallC, kJnzTC, kJnzEC, kGrpB0C, kGrpEC,
    kSkipStoreC, kSkipLoadC, lk_sc_expr_deps_clean_body, Blocks.get]
  apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
  refine sfExpr_vis_insert_stk hVOk hstkNone (by fperm hmL) fun okI rg1 vE1 vC1 vL1 vEs1 vAC1 m1
      hg1 hV1 hsn1 hm1 => ?_
  have hm1 : (MultiHeapInv rt rg1 (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
      Extra ⋆ Eq mR) m1 := by fperm hm1
  have hg01 := sf_geom_trans hgeom hg1
  by_cases hok0 : okI = 0#64
  · subst hok0; c0_hsteps
    exact hFail cap stk (sp - 1#64) sCap ws rg1 vE1 vC1 vL1 vEs1 vAC1 m1
      hg01 hstk hcapLe hwsLen hsCapLe hsCapFit hsn1 hV1 hm1
  c0_hsteps_nogrp
  rintro ⟨_Jgrow, ⟨⟩⟩ ⟨hJgrow, _⟩; dsimp only [Blocks.get] at hJgrow
  have hAfterGrow : ∀ (capG stkG : BitVec 64) (sCapG : Nat) (wsG : List (BitVec 64))
      (rgG : List RegionEntry) (mG : Mem 64),
      SameRegionsGeom regs0 rgG → stkG ≠ 0#64 → 64 ≤ capG.toNat → capG.toNat ≤ 0x01000000 →
      wsG.length = 2 * capG.toNat → 16 * capG.toNat ≤ sCapG → sCapG ≤ 2 ^ 64 →
      fs'.length + 4 ≤ capG.toNat → sfScExprStkWordsOk fs' wsG →
      sfHmapLive vE1 vAC1 liveBase stkG = none →
      (MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
       array64 stkG wsG ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
       lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
       Extra ⋆ Eq mR) mG →
      _Jgrow (capG, stkG, 1#32, ()) mG := fun capG stkG sCapG wsG rgG mG hgG hstkG hcpG hclG hwlG
        hscG hsfG hfit4 hwsOkG hsnG hmG => hJgrow (capG, stkG, 1#32, ()) mG
        (sfScExpr_comp_afterGrow_wp (Q := Q) (X := X) (e := e) (pool := pool) (env := env)
          (lparams := lparams) (blk := blk) (cap := cap) (stk := stk) (Jbrk := Jbrk) (L := L)
          (tag := tag)
          hGet hFr hSub0 hspSub htd0 hcurLive hTagMatch hfs'Live hV1 hgG hstkG hcpG hclG hwlG
          hscG hsfG hfit4 hwsOkG hsnG hmG hFail hPush)
  clear hJgrow
  have hAr := sfScExpr_grow_arith hcapPos hcapLe hspSub hfs'Le
  by_cases hGrow : fs'.length + 4 ≤ cap.toNat
  · have hultF := hAr.1 hGrow
    c0_hsteps_nogrp
    exact hAfterGrow cap stk sCap ws rg1 m1 hg01 hstk hcapPos hcapLe hwsLen hsCapLe hsCapFit
      hGrow hwsOk' hsn1 hm1
  · have hultT := hAr.2.1 hGrow
    have hnc := hAr.2.2.1; have huleF := hAr.2.2.2.1
    by_cases hBig : 2 * cap.toNat ≤ 0x01000000
    · have hMaxF := hAr.2.2.2.2.1 hBig
      c0_hsteps_nogrp
      apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
      refine sfArray64_realloc_step hstk (by omega) (by omega) (by omega) hwsLen hsCapLe hsCapFit
        hsn1 (by fperm hm1) fun np mN hres => ?_
      rcases hres with ⟨rfl, hmO⟩ |
          ⟨rgN, sCapN, wsN, hgN, hnp0, hscN, hsfN, hnpNone, hlenN, htakeN, hmN⟩
      · c0_hsteps_nogrp
        exact hFail cap stk (sp - 1#64) sCap ws rg1
          vE1 vC1 vL1 vEs1 vAC1 mN hg01 hstk hcapLe hwsLen hsCapLe hsCapFit
          hsn1 hV1 (by fperm hmO)
      · c0_hsteps_nogrp
        exact hAfterGrow (cap <<< (1 : Nat)) np sCapN wsN rgN mN (sf_geom_trans hg01 hgN)
          hnp0 (by omega) (by omega) (by omega) (by omega) hsfN (by omega)
          (sfScExprStkWordsOk_of_take hwsOk' (n := 2 * cap.toNat) (by omega) (by omega) (by omega)
            (by rw [htakeN, List.take_of_length_le (by omega)]))
          hnpNone (by fperm hmN)
    · have hMaxT := hAr.2.2.2.2.2 hBig
      c0_hsteps_nogrp
      exact hFail cap stk (sp - 1#64) sCap ws rg1 vE1 vC1 vL1 vEs1 vAC1 m1
        hg01 hstk hcapLe hwsLen hsCapLe hsCapFit hsn1 hV1 hm1

private def kCall32 (x : BitVec 32) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .call _ (bs := [Ty.bits 32]) _ k _ => k (x, ())
  | _ => .ret (.imm 0, ())

private theorem sfScExpr_tag_comp5_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool env e lparams blk vis cap stk sp cur td : BitVec 64} {t32 : BitVec 32}
    {Jbrk : Cont [i64, i64, i64, i32]} {L : Cont [i64, i64, i64]} {mL : Mem 64}
    (htCases : t32 = 5#32 ∨ t32 = 6#32 ∨ t32 = 7#32 ∨ t32 = 8#32 ∨ t32 = 10#32)
    (hCall : wp Γ Q X
      (sfScCompPushExpr rt pool env e lparams blk vis Jbrk L cap stk sp cur td t32) mL) :
    wp Γ Q X
      (lk_sc_expr_deps_clean_body Val Cont (rt, pool, env, e, lparams, blk, ())
        |> kFC |> kFC |> kFC |> kL0C |> kFC
        |> kCallC (bs := [i64]) (vis, ()) |> kFC
        |> kCallC (bs := []) ()
        |> kL0C |> kCallC (bs := [i64]) (0#64, ()) |> kFC
        |> kSkipStoreC 3 |> kSkipStoreC 3
        |> kGrpEC Jbrk |> kGrpB0C L (cap, stk, sp, ())
        |> kTC
        |> kLetC (ts := [Ty.bits 64]) (sp - (1 : BitVec 64), ())
        |> kSkipLoadC cur 4 |> kSkipLoadC td 5
        |> kL0C |> kLetC (ts := [Ty.bits 64]) (td >>> (1 : Nat), ())
        |> kFC |> kFC |> kL0C |> kFC
        |> kCallC (bs := [i64]) (0#64, ()) |> kFC
        |> kGrpB0C (ts := []) (fun _ _ => True) ()
        |> kCall32 t32) mL := by
  dsimp only [kTC, kFC, kL0C, kLetC, kCallC, kCall32, kJnzTC, kJnzEC, kGrpB0C, kGrpEC,
    kSkipStoreC, kSkipLoadC, lk_sc_expr_deps_clean_body, Blocks.get]
  rcases htCases with rfl | rfl | rfl | rfl | rfl <;> (
    c0_hsteps_nogrp
    rintro ⟨_Jcomp, ⟨⟩⟩ ⟨hJcomp, _⟩; dsimp only [Blocks.get] at hJcomp
    have hComp : _Jcomp (1#32, ()) mL := hJcomp (1#32, ()) mL hCall
    clear hJcomp; c0_hsteps_nogrp; try exact hComp)

private theorem sfScExpr_tag_wp (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {Q : Post [i32]} {rt pool env e lparams blk vis cap stk sp cur td : BitVec 64}
    {H : LkHeapMap} {ex : LkExpr} {lps : List LkName}
    {es capE lenE tombE verE upGenE : BitVec 64} {qiE tlE : BitVec 32} {slotsE : List LkEnvSlot}
    {namesPtr numNames : BitVec 64} {blkNms : List (BitVec 64)}
    {fs' : List (BitVec 64 × LkExpr × BitVec 64)}
    {regs0 regs : List RegionEntry} {live0 liveBase : AllocMap}
    {mR mL : Mem 64} {mCap sCap visAC : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {hdr : LeanObjHdr} {objs : List (BitVec 64)} {sc : List UInt8} {Re : Mem 64 → Prop}
    {Jbrk : Cont [i64, i64, i64, i32]} {L : Cont [i64, i64, i64]}
    (hrt0 : rt ≠ 0#64) (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hlps : LiveLpsIn H lparams lps)
    (hTabFr : SfEnvTableInFrame H env es capE lenE tombE verE upGenE qiE tlE slotsE mR)
    (hBlkFr : SfCleanBlkAt H blk namesPtr numNames blkNms mR)
    (hgeom : SameRegionsGeom regs0 regs) (hstk : stk ≠ 0#64)
    (hcapPos : 64 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap)
    (hsCapFit : sCap ≤ 2 ^ 64) (hspSub : (sp - (1 : BitVec 64)).toNat = fs'.length)
    (hfs'Le : fs'.length ≤ cap.toNat) (hwsOk' : sfScExprStkWordsOk fs' ws)
    (htd0 : (td &&& 1#64) = 0#64) (hcurLive : LiveExprIn H cur ex)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hinvL : LkLiveHeapInv rt H mL) (hcurns : isTaggedScalar cur = false)
    (hcCur : LkTwoZoneCtor H LkPersistMap.empty cur hdr.tag.toNat objs sc)
    (hmE : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ array64 (cur + 8#64) objs ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ Re) mL)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      region (vis + 32#64) (mCap - 32) ⋆ Eq mR) mL)
    (hFailAny : ∀ (capF stkF spF : BitVec 64) (sCapF : Nat) (wsF : List (BitVec 64))
        (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        SameRegionsGeom regs0 rgF → stkF ≠ 0#64 → capF.toNat ≤ 0x01000000 →
        wsF.length = 2 * capF.toNat → 16 * capF.toNat ≤ sCapF → sCapF ≤ 2 ^ 64 →
        sfHmapLive vE' vAC' liveBase stkF = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stkF sCapF) ⋆
         array64 stkF wsF ⋆
         region (stkF + BitVec.ofNat 64 (16 * capF.toNat)) (sCapF - 16 * capF.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR) mF →
        Jbrk (capF, stkF, spF, 0#32, ()) mF)
    (hPop : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 rgC → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR) mC →
        L (cap, stk, sp - (1 : BitVec 64), ()) mC)
    (ih : ∀ (st' : List (BitVec 64 × LkExpr × BitVec 64) × BitVec 64 × BitVec 64 × BitVec 64)
        (ml' : Mem 64),
        sfScExprMeasure st'.1 < sfScExprMeasure (fs' ++ [(cur, ex, td)]) →
        sfScExprLoopInv rt vis H regs0 liveBase (region (vis + 32#64) (mCap - 32)) mR st' ml' →
        L (st'.2.1, st'.2.2.1, st'.2.2.2, ()) ml') :
    wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (lk_sc_expr_deps_clean_body Val Cont (rt, pool, env, e, lparams, blk, ())
        |> kFC |> kFC |> kFC |> kL0C |> kFC
        |> kCallC (bs := [i64]) (vis, ()) |> kFC
        |> kCallC (bs := []) ()
        |> kL0C |> kCallC (bs := [i64]) (0#64, ()) |> kFC
        |> kSkipStoreC 3 |> kSkipStoreC 3
        |> kGrpEC Jbrk |> kGrpB0C L (cap, stk, sp, ())
        |> kTC
        |> kLetC (ts := [Ty.bits 64]) (sp - (1 : BitVec 64), ())
        |> kSkipLoadC cur 4 |> kSkipLoadC td 5
        |> kL0C |> kLetC (ts := [Ty.bits 64]) (td >>> (1 : Nat), ())
        |> kFC |> kFC |> kL0C |> kFC
        |> kCallC (bs := [i64]) (0#64, ()) |> kFC
        |> kGrpB0C (ts := []) (fun _ _ => True) ()) mL := by
  dsimp only [kTC, kFC, kL0C, kLetC, kCallC, kJnzTC, kJnzEC, kGrpB0C, kGrpEC,
    kSkipStoreC, kSkipLoadC, lk_sc_expr_deps_clean_body, Blocks.get, ↓reduceDIte]
  have hRealloc := sfCanonΓL1_has_mheap_realloc ro hnd
  have hIns := sfCanonΓL1_has_hmap_insert_sem ro hnd
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcurns])]
  refine ⟨hdr, _, by fperm hmE, ?_⟩
  have mkT : ∀ {t : Nat} {os : List (BitVec 64)} {s : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty cur t os s → hdr.tag = BitVec.ofNat 8 t := by
    intro t os s hc0
    rcases hcCur with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
    · rcases hc0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
      · rw [ho1] at ho2; injection ho2 with hEq; subst hEq
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
      · cases hp2
    · cases hp1
  cases ex with
  | bvar i =>
    rcases hcurLive with ⟨ip, hc0, _⟩
    rw [mkT hc0]; obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨ip, R0, by simpa using hR0, ?_⟩
    clear ih
    sym => fsteps_nogrp <;> ftactic =>
      first
      | exact hFailAny cap stk (sp - 1#64) sCap ws regs visE visCap visLen visEs visAC mL
          hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hmL
      | exact hPop regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
  | lit l =>
    rcases hcurLive with ⟨_, hc0, _⟩
    rw [mkT hc0]; clear ih; c0_hsteps
    exact hPop regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
  | fvar _ =>
    rcases hcurLive with ⟨_, hc0, _⟩
    rw [mkT hc0]; clear ih; c0_hsteps
    exact hFailAny cap stk (sp - 1#64) sCap ws regs visE visCap visLen visEs visAC mL
      hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hmL
  | mvar _ =>
    rcases hcurLive with ⟨_, hc0, _⟩
    rw [mkT hc0]; clear ih; c0_hsteps
    exact hFailAny cap stk (sp - 1#64) sCap ws regs visE visCap visLen visEs visAC mL
      hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hmL
  | sort u =>
    rcases hcurLive with ⟨up, hc0, hu, _⟩
    rw [mkT hc0]; obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨up, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_level_closed_gen ro hnd
    dsimp only [vals, Arg.val, sfScLevelClosedGenSpec]
    obtain ⟨mA, mB, huM, hdM, hMh, hRest⟩ := sep_iff.mp (by fperm hmL :
      (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
        (array64 stk ws ⋆
         region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR)) mL)
    refine ⟨hrt0, H, u, lps, regs,
      AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap, mB, hinvL, hu, hlps,
      sep_iff.mpr ⟨mA, mB, huM, hdM, hMh, rfl⟩, fun rc rg1 m1 hg1 hm1 => ?_⟩
    have hm1' : (MultiHeapInv rt rg1
        (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
        array64 stk ws ⋆
        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
        lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
        region (vis + 32#64) (mCap - 32) ⋆ Eq mR) m1 := by
      have h1 := sep_mono_r (fun _ h => h ▸ hRest) hm1; fperm h1
    clear ih
    by_cases hrc : rc = 0#32
    · subst hrc; c0_hsteps
      exact hFailAny cap stk (sp - 1#64) sCap ws rg1 visE visCap visLen visEs visAC m1
        (sf_geom_trans hgeom hg1) hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hm1'
    · c0_hsteps
      exact hPop rg1 visE visCap visLen visEs visAC m1 (sf_geom_trans hgeom hg1)
        hstkNone hVOk hm1'
  | const nm us =>
    rcases hcurLive with ⟨np, usp, hc0, hnm, hus, _⟩
    rw [mkT hc0]
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinvL hc0 (i := 1) (by simp)
    c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨np, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok_blk ro hnd
    dsimp only [vals, Arg.val, sfScNameOkBlkRoSpec]
    refine ⟨rt, H, nm, es, capE, lenE, tombE, verE, upGenE, qiE, tlE, slotsE,
      namesPtr, numNames, blkNms, hinvL, hnm, sfEnvTableInFrame_to_mem hTabFr (by fperm hmL),
      sfCleanBlkAt_of_frame hBlkFr (by fperm hmL), fun rc1 => ?_⟩
    by_cases hrc1 : rc1 = 0#32
    · subst hrc1; clear ih; c0_hsteps
      exact hFailAny cap stk (sp - 1#64) sCap ws regs visE visCap visLen visEs visAC mL
        hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hmL
    c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨usp, R1, by simpa [show 8 + 1 * 8 = 16 by decide, BitVec.add_assoc] using hR1, ?_⟩
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_level_list_closed_gen ro hnd
    dsimp only [vals, Arg.val, sfScLevelListClosedGenSpec]
    obtain ⟨mA, mB, huM, hdM, hMh, hRest⟩ := sep_iff.mp (by fperm hmL :
      (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
        (array64 stk ws ⋆
         region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR)) mL)
    refine ⟨hrt0, H, us, lps, regs,
      AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap, mB, hinvL, hus, hlps,
      sep_iff.mpr ⟨mA, mB, huM, hdM, hMh, rfl⟩, fun rc2 rg1 m1 hg1 hm1 => ?_⟩
    have hm1' : (MultiHeapInv rt rg1
        (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
        array64 stk ws ⋆
        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
        lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
        region (vis + 32#64) (mCap - 32) ⋆ Eq mR) m1 := by
      have h1 := sep_mono_r (fun _ h => h ▸ hRest) hm1; fperm h1
    clear ih
    by_cases hrc2 : rc2 = 0#32
    · subst hrc2; c0_hsteps
      exact hFailAny cap stk (sp - 1#64) sCap ws rg1 visE visCap visLen visEs visAC m1
        (sf_geom_trans hgeom hg1) hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hm1'
    · c0_hsteps
      exact hPop rg1 visE visCap visLen visEs visAC m1 (sf_geom_trans hgeom hg1)
        hstkNone hVOk hm1'
  | proj snm idx e0 =>
    rcases id hcurLive with ⟨snp, _, _, hc0, hsnp, _, _⟩
    rw [mkT hc0]
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    c0_hsteps_nogrp
    rintro ⟨_Jcomp, ⟨⟩⟩ ⟨hJcomp, _⟩; dsimp only [Blocks.get] at hJcomp
    have hComp : _Jcomp (1#32, ()) mL := hJcomp (1#32, ()) mL
      (sfScExpr_comp_wp (Q := Q) (X := fun _ _ _ _ => False) (e := e) (pool := pool)
        (env := env) (lparams := lparams) (blk := blk) (Jbrk := Jbrk) (L := L)
        (tag := 11#32) hRealloc hIns hGet hFr hSub0 hgeom hstk hcapPos hcapLe hwsLen
        hsCapLe hsCapFit hspSub hfs'Le hwsOk' htd0 hcurLive rfl hfs'Live hstkNone hVOk hmL
        hFailAny (fun st' ml' hlt hInv' => ih st' ml' hlt hInv'))
    clear hJcomp
    c0_hsteps_nogrp
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨snp, R0, by simpa using hR0, ?_⟩; c0_hsteps_nogrp
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok_blk ro hnd
    dsimp only [vals, Arg.val, sfScNameOkBlkRoSpec]
    refine ⟨rt, H, snm, es, capE, lenE, tombE, verE, upGenE, qiE, tlE, slotsE,
      namesPtr, numNames, blkNms, hinvL, hsnp, sfEnvTableInFrame_to_mem hTabFr (by fperm hmL),
      sfCleanBlkAt_of_frame hBlkFr (by fperm hmL), fun rc1 => ?_⟩
    by_cases hrc1 : rc1 = 0#32
    · subst hrc1; clear ih; c0_hsteps_nogrp
      exact hFailAny cap stk (sp - 1#64) sCap ws regs visE visCap visLen visEs visAC mL
        hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hmL
    c0_hsteps_nogrp; exact hComp
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ =>
    have hT : ∃ (eX : LkExpr) (t32 : BitVec 32),
        LiveExprIn H cur eX ∧
        (∀ fr ∈ fs' ++ [(cur, eX, td)], LiveExprIn H fr.1 fr.2.1) ∧
        hdr.tag.setWidth 32 = t32 ∧ sfScTagMatch eX t32 ∧
        (t32 = 5#32 ∨ t32 = 6#32 ∨ t32 = 7#32 ∨ t32 = 8#32 ∨ t32 = 10#32) ∧
        (∀ st', sfScExprMeasure st'.1 < sfScExprMeasure (fs' ++ [(cur, eX, td)]) →
          ∀ ml', sfScExprLoopInv rt vis H regs0 liveBase
            (region (vis + 32#64) (mCap - 32)) mR st' ml' →
            L (st'.2.1, st'.2.2.1, st'.2.2.2, ()) ml') := by
      first
      | (rcases id hcurLive with ⟨_, _, hc0, _, _⟩; rw [mkT hc0]
         exact ⟨_, 5#32, hcurLive, fun fr hfr => by
           rcases List.mem_append.mp hfr with h | h
           · exact hfs'Live fr h
           · simp only [List.mem_singleton] at h; subst h; exact hcurLive,
           rfl, rfl, Or.inl rfl, fun st' hlt ml' hI => ih st' ml' hlt hI⟩)
      | (rcases id hcurLive with ⟨_, _, _, hc0, _, _, _⟩; rw [mkT hc0]
         first
         | exact ⟨_, 6#32, hcurLive, fun fr hfr => by
             rcases List.mem_append.mp hfr with h | h
             · exact hfs'Live fr h
             · simp only [List.mem_singleton] at h; subst h; exact hcurLive,
             rfl, rfl, Or.inr (Or.inl rfl), fun st' hlt ml' hI => ih st' ml' hlt hI⟩
         | exact ⟨_, 7#32, hcurLive, fun fr hfr => by
             rcases List.mem_append.mp hfr with h | h
             · exact hfs'Live fr h
             · simp only [List.mem_singleton] at h; subst h; exact hcurLive,
             rfl, rfl, Or.inr (Or.inr (Or.inl rfl)), fun st' hlt ml' hI => ih st' ml' hlt hI⟩)
      | (rcases id hcurLive with ⟨_, _, _, _, hc0, _, _, _, _⟩; rw [mkT hc0]
         exact ⟨_, 8#32, hcurLive, fun fr hfr => by
           rcases List.mem_append.mp hfr with h | h
           · exact hfs'Live fr h
           · simp only [List.mem_singleton] at h; subst h; exact hcurLive,
           rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
           fun st' hlt ml' hI => ih st' ml' hlt hI⟩)
      | (rcases id hcurLive with ⟨_, _, hc0, _, _⟩; rw [mkT hc0]
         exact ⟨_, 10#32, hcurLive, fun fr hfr => by
           rcases List.mem_append.mp hfr with h | h
           · exact hfs'Live fr h
           · simp only [List.mem_singleton] at h; subst h; exact hcurLive,
           rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
           fun st' hlt ml' hI => ih st' ml' hlt hI⟩)
    obtain ⟨eX, t32, hcurX, _, htEq, htM, htCases, hihX⟩ := hT
    rw [htEq]
    have hCall : wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
        (sfScCompPushExpr rt pool env e lparams blk vis Jbrk L cap stk sp cur td t32)
        mL :=
      sfScExpr_comp_wp (Q := Q) (X := fun _ _ _ _ => False) (e := e) (pool := pool)
        (env := env) (lparams := lparams) (blk := blk) (Jbrk := Jbrk) (L := L) (ex := eX)
        (tag := t32) hRealloc hIns hGet hFr hSub0 hgeom hstk hcapPos hcapLe hwsLen
        hsCapLe hsCapFit hspSub hfs'Le hwsOk' htd0 hcurX htM hfs'Live hstkNone hVOk hmL
        hFailAny (fun st' ml' hlt hInv' => hihX st' hlt ml' hInv')
    exact sfScExpr_tag_comp5_wp htCases hCall

public section

/-! ## 1. General `lk_sc_expr_deps_clean` (`blk ≠ 0`) WP (ALL 12 `LkExpr` Ctors) -/

/-- General `lk_sc_expr_deps_clean` spec for non-null `LkCleanBlock *blk` (`SfCleanBlkAt`),
handling all 12 `LkExpr` constructors and arbitrary power-of-2 `LkEnv` tables. -/
@[expose] def sfScExprDepsCleanBlkGenSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, env, e, lparams, blk, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (eE : LkExpr) (lps : List LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot)
      (namesPtr numNames : BitVec 64) (blkNms : List (BitVec 64))
      (regs0 : List RegionEntry) (live0 : AllocMap) (mR : Mem 64),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e eE ∧ LiveLpsIn H lparams lps ∧
      SfEnvTableInFrame H env es cap len tomb ver upGen qi tl slots mR ∧
      SfCleanBlkAt H blk namesPtr numNames blkNms mR ∧
      (MultiHeapInv rt regs0 live0 ⋆ Eq mR) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (rc, ()) m'

/-- Direct `sfCanonΓL1` lift of `lk_sc_expr_deps_clean` for `blk ≠ 0` (`SfCleanBlkAt`). -/
theorem sfCanonΓL1_has_sc_expr_deps_clean_blk_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_deps_clean" sfScExprDepsCleanBlkGenSpec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sub_filt_cc (fun (f : Fn) =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_cc (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hHm : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkHashMap_fns :=
    list_sub_filt_cc (fun (f : Fn) => f.name == "lk_hmap_init" || f.name == "lk_hmap_destroy" ||
      f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
       lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using
      lkCore_sub_of_parts hMh hObj (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) hHm (List.nil_sublist _)
  have hCk : List.Sublist
      [lk_sc_name_ok, lk_sc_level_closed, lk_sc_level_list_closed, lk_sc_expr_deps_clean]
      lkStd3CleanCheck_fns :=
    list_sub_filt_cc (fun (f : Fn) => f.name == "lk_sc_name_ok" ||
      f.name == "lk_sc_level_closed" || f.name == "lk_sc_level_list_closed" ||
      f.name == "lk_sc_expr_deps_clean") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert, lk_sc_name_ok,
      lk_sc_level_closed, lk_sc_level_list_closed]) (f := lk_sc_expr_deps_clean)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      scCore_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_expr_deps_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, env, e, lparams, blk, ⟨⟩⟩ m0 Q
    ⟨hrt0, H, eE, lps, es, capE, lenE, tombE, verE, upGenE, qiE, tlE, slotsE,
     namesPtr, numNames, blkNms, regs0, live0, mR, hinv0, heE, hlps, hTabFr, hBlkFr, hm0, hQ⟩
  dsimp [lk_sc_expr_deps_clean]; unfold Func.wp lk_sc_expr_deps_clean_body
  have hFr : SfLiveHeapInFrame rt H live0 mR := sfLiveHeapInFrame_of_inv hinv0 hm0
  have henv0 : env ≠ 0#64 := hTabFr.1
  obtain ⟨he0, hens, _, _, _, _, _, _, _, _, _, _⟩ := liveExpr_base_e hinv0 heE
  have heAnd0 := (isTaggedScalar_false_iff_and1_eq e).mp hens
  have hFree := FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
  have hRealloc := sfCanonΓL1_has_mheap_realloc ro hnd
  have hDest := sfCanonΓL1_has_hmap_destroy ro hnd
  have hGetOr := sfCanonΓL1_has_hmap_get_or ro hnd
  have hIns := sfCanonΓL1_has_hmap_insert_sem ro hnd
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  c0_hsteps
  apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
  dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs0, live0, Eq mR, hm0, fun vis m1 hresV => ?_⟩
  rcases hresV with ⟨rfl, _, hm1⟩ |
      ⟨regs1, mCap, hg1, hvis0, _, hle32, _, _, _, hmCapFit, hvisNone0, hm1⟩
  · c0_hsteps; exact hQ 0#32 regs0 m1 (SameRegionsGeom.refl _) hm1
  have hm32 : 32 ≤ mCap := by change 32 ≤ mCap at hle32; exact hle32
  have hmCapLe : mCap ≤ 2 ^ 64 := by omega
  have hspV := FullWpBadHdr.sf_region_split (a := vis) (n₁ := 32) (n₂ := mCap - 32) (m := m1)
    (R := MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR)
    (by omega) (by rw [show 32 + (mCap - 32) = mCap by omega]; fperm hm1)
  obtain ⟨vws, hvLen, hm1v⟩ := sf_region_split_u64s (n := 4) (base := vis) (m := m1)
    (R := region (vis + 32#64) (mCap - 32) ⋆
      MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR)
    (by decide) (by fperm hspV)
  rcases vws with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hvLen
  have hm1h : (lkHmapHdrMem vis v0 v1 v2 v3 ⋆ (region (vis + 32#64) (mCap - 32) ⋆
      MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR)) m1 := by
    unfold lkHmapHdrMem; simp only [array64, sep_emp, BitVec.add_assoc] at hm1v; fperm hm1v
  c0_hsteps
  apply wp_call_of_spec; apply sfCanonΓL1_has_hmap_init ro hnd
  dsimp only [vals, Arg.val, lkHmapInitSpec]
  refine ⟨v0, v1, v2, v3, region (vis + 32#64) (mCap - 32) ⋆
    MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR, hm1h, fun m2 hm2 => ?_⟩
  c0_hsteps
  apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
  dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs1, AllocMap.insert live0 vis mCap,
    lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (mCap - 32) ⋆ Eq mR,
    by fperm hm2, fun stk0 m3 hresS => ?_⟩
  let liveBase := AllocMap.insert live0 vis mCap
  have hSub0 : ∀ p c, live0 p = some c → liveBase p = some c := fun p c hp => by
    dsimp only [liveBase]
    have hne : p ≠ vis := fun h => by subst h; rw [hvisNone0] at hp; cases hp
    rw [AllocMap.insert_ne _ hne]; exact hp
  have hVOk0 : SfVisOk liveBase 0#64 0#64 0#64 [] 0 :=
    ⟨fun h => absurd rfl h, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => absurd rfl h⟩
  rcases hresS with ⟨rfl, _, hm3⟩ |
      ⟨regs2, sCap0, hg2, hstk0, _, hle1024, _, _, _, hsFit0, hstkNone0, hm3⟩
  · c0_hsteps
    apply wp_call_of_spec; apply hDest; dsimp only [vals, Arg.val]
    refine sfVis_destroy_step hVOk0
      (by simp only [sfHmapLive, lkSlot24BufFoot, ↓reduceIte, sep_emp]; fperm hm3)
      fun rgD mD hgD hmD => ?_
    have h4 : (array64 vis [0#64, 0#64, 0#64, 0#64] ⋆
        (region (vis + 32#64) (mCap - 32) ⋆ MultiHeapInv rt rgD liveBase ⋆ Eq mR)) mD := by
      simp only [array64, sep_emp, BitVec.add_assoc]; unfold lkHmapHdrMem at hmD; fperm hmD
    have hR32 := sep_mono (P' := region vis 32) (fun _ ha => array64_to_region (by simp) ha) h4
    have hR32' : ((region vis 32 ⋆ region (vis + 32#64) (mCap - 32)) ⋆
        (MultiHeapInv rt rgD liveBase ⋆ Eq mR)) mD := by fperm hR32
    rw [region_merge_eq (a := vis) (n1 := 32) (n2 := mCap - 32) (n := mCap)
      (by omega) hmCapLe] at hR32'
    have hErV : AllocMap.erase liveBase vis = live0 := by
      funext q; by_cases hq : q = vis
      · subst hq; dsimp only [liveBase]; rw [AllocMap.erase_self, hvisNone0]
      · dsimp only [liveBase]; rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
    refine ⟨rgD, liveBase, Eq mR, ?_⟩
    rw [ite_eq_right hvis0]
    refine ⟨mCap, AllocMap.insert_self _ _ _, by fperm hR32', fun rgF mF hgF hmF => ?_⟩
    rw [hErV] at hmF; c0_hsteps
    exact hQ 0#32 rgF mF (sf_geom_trans (sf_geom_trans hg1 hgD) hgF) hmF
  have hs1024 : 1024 ≤ sCap0 := by change 1024 ≤ sCap0 at hle1024; exact hle1024
  have hspS := FullWpBadHdr.sf_region_split (a := stk0) (n₁ := 1024) (n₂ := sCap0 - 1024) (m := m3)
    (R := MultiHeapInv rt regs2 (AllocMap.insert liveBase stk0 sCap0) ⋆
      lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (mCap - 32) ⋆ Eq mR)
    (by omega) (by rw [show 1024 + (sCap0 - 1024) = sCap0 by omega]; fperm hm3)
  obtain ⟨ws0, hws0Len, hm3a⟩ := sf_region_split_u64s (n := 128) (base := stk0) (m := m3)
    (R := region (stk0 + 1024#64) (sCap0 - 1024) ⋆
      MultiHeapInv rt regs2 (AllocMap.insert liveBase stk0 sCap0) ⋆
      lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (mCap - 32) ⋆ Eq mR)
    (by decide) (by fperm hspS)
  have hfoc0 := sfArray64_focus_pair_bv (stk := stk0) (t := 0#64) (idx := 0) (ws := ws0)
    rfl (by decide) (by omega) (by omega) (by fperm hm3a)
  simp only [show (0#64 : BitVec 64) <<< (1 : Nat) = 0#64 by decide] at hfoc0
  clear hm3a hspS hm3 hm2 hm1h hm1v hspV hm1
  sym => fsteps_nogrp; ftactic =>
    rename_i m4 hm4
    have hm4a := sfArray64_unfocus_pair_bv (stk := stk0) (t := 0#64) (v0 := e) (v1 := 0#64)
      (ws := ws0) (idx := 0)
      (by simp only [show (0#64 : BitVec 64) <<< (1 : Nat) = 0#64 by decide]; fperm hm4)
      rfl (by decide) (by omega) (by omega)
    rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
    refine wp_while_record_mem (ts := [i64, i64, i64])
      (α := List (BitVec 64 × LkExpr × BitVec 64) × BitVec 64 × BitVec 64 × BitVec 64)
      (fun s => (s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => sfScExprMeasure s.1)
      (sfScExprLoopInv rt vis H regs0 liveBase (region (vis + 32#64) (mCap - 32)) mR)
      (fun _L hL => hL ([(e, eE, 0#64)], 64#64, stk0, 1#64) m4
        ⟨regs2, sCap0, (ws0.set 0 e).set 1 0#64, 0#64, 0#64, 0#64, [], 0,
          sf_geom_trans hg1 hg2, hstk0, by decide, by decide, by simp [hws0Len],
          by simpa using hs1024, by omega, rfl, by simp,
          ⟨by simp [hws0Len], fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simp [List.getElem_set_ne, List.getElem_set_self]⟩,
          fun fr hfr => by simp only [List.mem_singleton] at hfr; subst hfr; exact heE,
          by simpa [sfHmapLive, liveBase] using hstkNone0, hVOk0,
          by simp only [sfHmapLive, lkSlot24BufFoot, ↓reduceIte, sep_emp]; fperm hm4a⟩)
      fun _L ⟨fs, cap, stk, sp⟩ mL
        ⟨regs, sCap, ws, visE, visCap, visLen, visEs, visAC,
         hgeom, hstk, hcapPos, hcapLe, hwsLen, hsCapLe, hsCapFit,
         hspLen, hfsLe, hwsOk, hfsLive, hstkNone, hVOk, hmL⟩ ih => ?_
    dsimp only [Blocks.get]
    by_cases hsp0 : sp = 0#64
    · subst hsp0; clear ih
      have hBr := hJbrk (cap, stk, 0#64, 1#32, ()) mL
        (sfScExpr_break_wp hDest hFree hgeom hvis0 hm32 hmCapLe hvisNone0 hstk hcapLe hwsLen
          hsCapLe hsCapFit hstkNone hVOk hmL hQ)
      clear hJbrk; c0_hsteps; exact hBr
    have hspPos : 0 < sp.toNat := Nat.pos_of_ne_zero fun h => hsp0 (BitVec.eq_of_toNat_eq h)
    have hgt0 : BitVec.ult 0#64 sp = true := by unfold BitVec.ult; exact decide_eq_true hspPos
    have hfsNe : fs ≠ [] := fun h => by rw [h] at hspLen; exact hsp0 (BitVec.eq_of_toNat_eq hspLen)
    obtain ⟨fs', ⟨cur, ex, td⟩, rfl⟩ := list_exists_snoc_cc hfsNe
    have hspSub : (sp - (1 : BitVec 64)).toNat = fs'.length := by
      rw [bv64_sub1_toNat_cc (by rw [hspLen, List.length_append]; simp), hspLen, List.length_append]
      simp
    have hfs'Lt : fs'.length < cap.toNat := by
      rw [List.length_append] at hfsLe; simp at hfsLe; omega
    have hfs'Le : fs'.length ≤ cap.toNat := Nat.le_of_lt hfs'Lt
    have hfoc := sfArray64_focus_pair_bv (stk := stk) (t := sp - (1 : BitVec 64))
      (idx := fs'.length) (ws := ws) hspSub (by omega) (by omega) (by omega) (by fperm hmL)
    obtain ⟨_, hgetCur, hgetTd, hwsOk'⟩ := sfScExprStkWordsOk_pop hwsOk
    rw [hgetCur, hgetTd] at hfoc
    have hcurLive : LiveExprIn H cur ex := hfsLive (cur, ex, td) (by simp)
    have hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 :=
      fun fr hfr => hfsLive fr (List.mem_append_left _ hfr)
    have hFailAny : ∀ (capF stkF spF : BitVec 64) (sCapF : Nat) (wsF : List (BitVec 64))
        (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        SameRegionsGeom regs0 rgF → stkF ≠ 0#64 → capF.toNat ≤ 0x01000000 →
        wsF.length = 2 * capF.toNat → 16 * capF.toNat ≤ sCapF → sCapF ≤ 2 ^ 64 →
        sfHmapLive vE' vAC' liveBase stkF = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stkF sCapF) ⋆
         array64 stkF wsF ⋆
         region (stkF + BitVec.ofNat 64 (16 * capF.toNat)) (sCapF - 16 * capF.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR) mF →
        _Jbrk (capF, stkF, spF, 0#32, ()) mF :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ hgF hstkF hclF hwlF hscF hsfF hsnF hVF hmF =>
        hJbrk _ _ (sfScExpr_break_wp hDest hFree hgF hvis0 hm32 hmCapLe hvisNone0 hstkF hclF
          hwlF hscF hsfF hsnF hVF hmF hQ)
    have hPop : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 rgC → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         region (vis + 32#64) (mCap - 32) ⋆ Eq mR) mC →
        _L (cap, stk, sp - (1 : BitVec 64), ()) mC :=
      fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
        ih (fs', cap, stk, sp - (1 : BitVec 64)) mC
        (by
          dsimp only; rw [sfScExprMeasure_append]
          unfold sfScExprMeasure; simp only [List.map_cons, List.map_nil, sfExprStkMeasure]
          cases ((td &&& 1#64) != 0#64) <;> simp <;> omega)
        ⟨rgC, sCap, ws, vE', vC', vL', vEs', vAC', hgC, hstk, hcapPos, hcapLe, hwsLen,
          hsCapLe, hsCapFit, hspSub, hfs'Le, hwsOk', hfs'Live, hsnC, hVC, hmC⟩
    by_cases hpost : (td &&& 1#64) ≠ 0#64
    · have hPack := And.intro trivial hmL; clear hmL
      sym => fsteps_nogrp; ftactic =>
        have hmL := hPack.2; clear hPack hfoc
        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
        refine sfExpr_vis_insert_stk hVOk hstkNone (by fperm hmL) fun okI rg1 vE1 vC1 vL1 vEs1
            vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
        have hm1 : (MultiHeapInv rt rg1
            (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stk sCap) ⋆
            array64 stk ws ⋆
            region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
            lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
            region (vis + 32#64) (mCap - 32) ⋆ Eq mR) m1 := by fperm hm1
        clear ih hJbrk
        by_cases hok0 : okI = 0#64
        · subst hok0; c0_hsteps
          exact hFailAny cap stk (sp - 1#64) sCap ws rg1 vE1 vC1 vL1 vEs1 vAC1 m1
            (sf_geom_trans hgeom hg1) hstk hcapLe hwsLen hsCapLe hsCapFit hsn1 hV1 hm1
        · c0_hsteps
          exact hPop rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (sf_geom_trans hgeom hg1) hsn1 hV1 hm1
    · have htd0 : (td &&& 1#64) = 0#64 := Decidable.of_not_not hpost
      have hinvL := sfExpr_liveAt hFr hSub0 hVOk hstkNone (R := array64 stk ws ⋆
        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
        lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC)
        (by fperm hmL)
      obtain ⟨hcur0, hcurns, hdr, objs, sc, Re, hcCur, _, _, _, _, hmE⟩ :=
        liveExpr_base_e hinvL hcurLive
      have hcurAnd := (isTaggedScalar_false_iff_and1_eq cur).mp hcurns
      have hPack := And.intro hmL hmE; clear hmL hmE
      sym => fsteps_nogrp; ftactic =>
        obtain ⟨hmL, hmE⟩ := hPack; clear hfoc
        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
        refine sfVis_getOr_step hVOk (by fperm hmL) fun seen => ?_
        by_cases hcyc : seen = 0xFFFFFFFFFFFFFFFF#64
        · subst hcyc; clear ih hJbrk; c0_hsteps
          exact hFailAny cap stk (sp - 1#64) sCap ws regs visE visCap visLen visEs visAC mL
            hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hmL
        c0_hsteps_nogrp
        rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩; dsimp only [Blocks.get] at hJtag
        by_cases hskip : seen ≠ 0#64 ∧ seen.ule ((td >>> (1 : Nat)) + 1#64) = true
        · rcases hskip with ⟨hsne, hsle⟩; clear ih hJbrk hJtag; c0_hsteps
          exact hPop regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
        have hNoSkip : seen = 0#64 ∨ seen.ule ((td >>> (1 : Nat)) + 1#64) = false := by
          by_cases h0 : seen = 0#64
          · exact Or.inl h0
          · exact Or.inr (Bool.eq_false_iff.mpr fun h => hskip ⟨h0, h⟩)
        have hStepTag : _Jtag () mL := hJtag () mL
          (sfScExpr_tag_wp ro hnd (Q := Q) (e := e) (pool := pool) (env := env) (lparams := lparams)
            (blk := blk) (Jbrk := _Jbrk) (L := _L) hrt0 hFr hSub0 hlps hTabFr hBlkFr hgeom hstk
            hcapPos hcapLe hwsLen
            hsCapLe hsCapFit hspSub hfs'Le hwsOk' htd0 hcurLive hfs'Live hstkNone hVOk hinvL
            hcurns hcCur hmE hmL hFailAny hPop ih)
        clear hJtag
        rcases hNoSkip with rfl | huleF
        · c0_hsteps_nogrp; try exact hStepTag
        · by_cases h0 : seen = 0#64
          · subst h0; c0_hsteps_nogrp; try exact hStepTag
          · c0_hsteps_nogrp; try exact hStepTag

end

#assert_std3 sfScExprDepsCleanBlkGenSpec
#assert_std3 sfCanonΓL1_has_sc_expr_deps_clean_blk_gen

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanExpr
