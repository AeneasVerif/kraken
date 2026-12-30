/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Stage-1 Direct-Engine Discharge — Shard 3: `0`-TC-Hyp Compiled `lk_v2_ind_tc_check`
  on `.sort uE` & Full `0`-TC-Hyp Compiled Stage-1 on `Nat : Type`
  (`SingleFile/UnivV2IndObsS1CloseSortCheck`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Unconditional `0`-TC-Hyp Compiled `lk_v2_ind_tc_check` on `.sort uE`
   (`v2IndSem_tcCheck_sort_ngPfx_of_canon`):**
   steps real compiled `lk_v2_ind_tc_check` (`lk_sf_v2_alloc_tc` → `lk_tc_check` →
   `lean__tc_check` → `lean__tc_infer_type_core` on tag `3#32`, covering ALL branches: `c0` OOM,
   `c0` cache hit, and `c0` cache miss → `lk_tc_check_level` → `lk_inc` → `lk_level_mk_succ` →
   `lk_expr_mk_sort` → `lk_expr_map_insert` into `td.c0` → `lk_sf_v2_free_tc`) inside
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO TC hypotheses and ZERO cache
   preconditions**, proving `v2IndTcPost` + `td'.ngPfx = td.ngPfx ∧ LkHeapLeOn (HeapReach H
   (rcSupp (bagSingle td.ngPfx))) H H'` + `(r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)`!
2. **Complete `0`-TC-Hyp Discharge of `v2IndSemS1CheckOnly` on `.sort uE` Inductives
   (`v2IndSem_s1CheckOnly_sort_of_canon`):**
   discharges the ENTIRE `v2IndSemS1CheckOnly` with **ZERO TC hypotheses** for EVERY inductive
   with `lkIt.type = .sort uE`, `lkLevelToVLevel lps' uE = some uV`, and `uV.eval v + 2 ≤ 8`
   (covering `Nat : Type`, `Bool : Type`, `Unit : Type`, `Empty : Type`, `True : Prop`,
   `False : Prop`)!
3. **100% `0`-TC-Hyp Full Compiled Stage-1 (`lk_v2_ind_check_type`) on `.sort uE` & `Nat : Type`
   (`v2IndSem_stage1_check_type_sort_zeroTcHyp`, `v2IndSem_stage1_check_type_nat_zeroTcHyp`):**
   delivers `v2Stage1CheckOkCastB ∧ V2IndObsWireSt1` on real compiled `sfV2IndCanonPreEnv` with
   **ZERO TC hypotheses of any kind**!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsS1CloseSortCheck leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseSortCheck

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.Infer TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
  Spec.TcEnvMetaCastInv
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcDefEqDeltaWpBase (liveExprIn_lkObjTagSpec liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp liveExprIn_ne_zero)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach heapReach_mono_leOn_sub lkHeapReachPart
  lkHeapReachPart_strictSub lkHeapMpzBoundWfOnReach_of_leOn)
open UnivMpzBoundLeNats (LkNameNatsBound liveNameIn_to_natsBound lkHeapMpzBoundWfOnReach_rcAdd1
  liveLevelIn_natsBound_mpzOnReach liveExprIn_natsBound_mpzOnReach liveNameIn_natsBound_mpzOnReach)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivMpzBoundLeLInstLvl1 (lkAlgLe_level_mk_succ lkAlgLe_expr_mk_sort)
open UnivMpzBoundLeLInstExpr1 (reach_to_lvlNb)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (LkExprLevelsBound)
open UnivGEnvIndBase (GEnvIndState)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundHelpers (v2IndTcCheckSpec v2IndTcExprWrapSpec)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecksBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFinalCloseTcBridge (v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeWhnf
open UnivV2IndObsFieldBridgeWhnf2a
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2IndObsS1CloseBase UnivV2IndObsS1CloseWalk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Private Helpers: `c0` Cache Buffer Update, `lps` NatsBound, & `c0` Insert -/

private theorem scs_ext_some_ne0 {rt p : BitVec 64} {c : Nat} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m)
    (hp : ext p = some c) : p ≠ 0#64 := by
  have hRegs : ∀ {rs : List RegionEntry} {mR : Mem 64},
      regionsMem rs mR → multiLive rs p = some c → p ≠ 0#64 := by
    intro rs; induction rs with
    | nil => intro _ _ h; simp [multiLive, AllocMap.empty] at h
    | cons r tl ih =>
      intro mR hmR hL
      obtain ⟨mr, mtl, _, _, hmr, hmtl⟩ := sep_iff.mp hmR
      unfold multiLive at hL
      cases hrl : r.live p with
      | some c' =>
        rw [hrl] at hL; cases hL
        rcases hmr with ⟨_, hawf, hliveEq, _⟩; rw [← hliveEq] at hrl
        exact (LeanQbe.T.Std.Alloc.Proofs.Lib.liveAt_some_bounds hawf.1 hrl).1
      | none => rw [hrl] at hL; exact ih hmtl hL
  obtain ⟨mZ, _, _, _, ⟨_, hmCore⟩, _⟩ := sep_iff.mp hm
  obtain ⟨mC, _, _, _, hCore, _⟩ := sep_iff.mp hmCore
  rcases hCore with ⟨regs, live, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hExtLive, _, _, hmC⟩
  obtain ⟨mMH, _, _, _, hmMH, _⟩ := sep_iff.mp (by fperm hmC : (MultiHeapInv rt regs live ⋆ _) mC)
  rcases hmMH with ⟨st, _, rfl, rfl, hmSt⟩
  obtain ⟨mRegs, _, _, _, hmRegs, _⟩ :=
    sep_iff.mp (by unfold mheapMem at hmSt; fperm hmSt : (regionsMem st.regs ⋆ _) mMH)
  exact hRegs hmRegs (hExtLive p c hp)

private theorem scs_reach_to_lpsNb {H : LkHeapMap} {R : BitVec 64 → Nat}
    (hBnd : LkHeapMpzBoundWfOnReach H (rcSupp R)) :
    ∀ {p : BitVec 64} {lps : List LkName},
      LiveLpsIn H p lps → HeapReach H (rcSupp R) p → ∀ nm ∈ lps, LkNameNatsBound nm
  | _, [], _, _, _, h => nomatch h
  | p, nm :: rest, ⟨hp0, tp, hc, hnm, htl⟩, hRp, x, hx => by
    have hSub := lkHeapReachPart_strictSub hBnd
    have hle : LkHeapLeOn (HeapReach H (rcSupp R)) H (lkHeapReachPart H (rcSupp R)) :=
      fun q o hr hq => by
        classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hq,
          rfl, rfl, rfl, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hE := (v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)).1
      exact liveNameIn_to_natsBound hSub.2.1
        (liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hRp hE) hnm)
    · have hE := (v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)).1
      exact scs_reach_to_lpsNb hBnd htl (TwoZoneReach.step hRp hE) x hx'

private theorem scs_liveLps_ne_zero {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : p ≠ 0#64 := by
  cases lps with
  | nil => simp only [LiveLpsIn, LkListRealizes] at h; rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

private theorem scs_cacheBuf_upd_c0 {td : LkDecodeTcStateData} {c0' : LkDecodeExprMapData}
    {q : BitVec 64} {c : Nat}
    (hDisj : c0'.es ≠ 0#64 →
      (td.c1.es ≠ 0#64 → c0'.es ≠ td.c1.es) ∧ (td.c2.es ≠ 0#64 → c0'.es ≠ td.c2.es) ∧
      (td.c3.es ≠ 0#64 → c0'.es ≠ td.c3.es) ∧ (td.c4.es ≠ 0#64 → c0'.es ≠ td.c4.es) ∧
      (td.s0.es ≠ 0#64 → c0'.es ≠ td.s0.es) ∧ (td.s1.es ≠ 0#64 → c0'.es ≠ td.s1.es))
    (h : (c0'.es ≠ 0#64 ∧ q = c0'.es ∧ c0'.tokEs = some c) ∨
         ((td.c0.es ≠ 0#64 → q ≠ td.c0.es) ∧ v2TcCacheBufs td q = some c)) :
    v2TcCacheBufs { td with c0 := c0' } q = some c := by
  have stepIn : ∀ {a : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (es ≠ 0#64 ∧ q = es ∧ tok = some c) ∨ ((es ≠ 0#64 → q ≠ es) ∧ a q = some c) →
      (if es = 0#64 then a else
        match tok with | some k => AllocMap.insert a es k | none => a) q = some c :=
    fun h1 => v2Obs_fb2_cacheBuf_ins.mpr (h1.imp id fun ⟨hn, ha⟩ => ⟨fun h0 _ => hn h0, ha⟩)
  unfold v2TcCacheBufs at h ⊢; dsimp only
  rcases h with ⟨h0, rfl, htk⟩ | ⟨hne0, hb⟩
  · obtain ⟨hn1, hn2, hn3, hn4, hns0, hns1⟩ := hDisj h0
    exact stepIn (Or.inr ⟨hns1, stepIn (Or.inr ⟨hns0, stepIn (Or.inr ⟨hn4,
      stepIn (Or.inr ⟨hn3, stepIn (Or.inr ⟨hn2, stepIn (Or.inr ⟨hn1,
        stepIn (Or.inl ⟨h0, rfl, htk⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · rcases v2Obs_fb2_cacheBuf_ins.mp hb with h1 | ⟨hn1, hb⟩; exact stepIn (Or.inl h1)
    refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn1, ?_⟩)
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with h2 | ⟨hn2, hb⟩; exact stepIn (Or.inl h2)
    refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn2, ?_⟩)
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with h3 | ⟨hn3, hb⟩; exact stepIn (Or.inl h3)
    refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn3, ?_⟩)
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with h4 | ⟨hn4, hb⟩; exact stepIn (Or.inl h4)
    refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn4, ?_⟩)
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with h5 | ⟨hn5, hb⟩; exact stepIn (Or.inl h5)
    refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn5, ?_⟩)
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with h6 | ⟨hn6, hb⟩; exact stepIn (Or.inl h6)
    refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn6, ?_⟩)
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with ⟨h00, hq0, _⟩ | ⟨_, hb0⟩
    · exact absurd hq0 (hne0 h00)
    · simp [AllocMap.empty] at hb0

private theorem scs_extFramed_of_split_tc {H : LkHeapMap} {ext : AllocMap}
    {rt pool envRaw stRaw tc lh ln lp lps rd fuel dnm nms : BitVec 64} {ds er err pad : BitVec 32}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Freg Fout : Mem 64 → Prop}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout) :
    LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 fuel err pad 0#64 0#64 dnm 0#64 nms ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) := by
  intro q c hq mx hmx
  rcases hSplit q c hq with ⟨_, rfl⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
  · exact sep_mem_of_left (by unfold sfTcMem at hmx; fperm hmx) fun _ => v2Obs_fb2_cell64_mem_base
  · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx)
      fun _ => v2Obs_fb2_cell64_mem_base
  · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
      fun _ => v2Obs_fb2_env_base_in_mem hEnv
  · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
      fun _ => v2Obs_fb2_env_es_in_mem hEnv hne
  · exact sep_mem_of_left (by fperm hmx : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) mx)
      fun _ => v2_cacheBufs_mem_td hbuf
  · exact sep_mem_of_left (by fperm hmx : (Fout ⋆ _) mx) hF

private theorem scs_swap_tc_env {Ha Hb : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {ed : LkDecodeEnvData}
    {P0 : Mem 64 → Prop} {mx : Mem 64}
    (h : (td.mem (Ha, ext) stRaw rt pool envRaw ⋆ ed.mem (Ha, ext) envRaw ⋆ P0) mx) :
    (td.mem (Hb, ext) stRaw rt pool envRaw ⋆ ed.mem (Hb, ext) envRaw ⋆ P0) mx := by
  have h1 := sep_mono (fun _ hx => v2_pos_tc_mem_mono (HA := Ha) (HB := Hb) hx)
    (by fperm h : (td.mem (Ha, ext) stRaw rt pool envRaw ⋆ _) mx)
  have h2 := sep_mono (fun _ hx => v2_pos_env_mem_mono (HA := Ha) (HB := Hb) hx)
    (by fperm h1 : (ed.mem (Ha, ext) envRaw ⋆ _) mx)
  fperm h2

private theorem scs_c0_insert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k3 : Nat} (hk3 : minFloor + 3 * stepCost ≤ k3) (hmb3 : k3 ≤ maxB)
    {rt pool envRaw stRaw tc e tOk lh ln lp lps fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H0 H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {R : Bag} {uE : LkLevel}
    {Freg Fout : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpE}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R))))) H0 H)
    (hInv : v2HeapInv H (rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) tOk))
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (htNe : tOk ≠ 0#64) (he : LiveExprIn H e (.sort uE))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e)
    (htL : LiveExprIn H tOk (.sort (.succ uE)))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m)
    (hQ : ∀ (ok : Bool) (r dnm' : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H0 H' →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagSingle td.ngPfx))) H0 H' →
      (∀ q c, ext q = some c → q ≠ td.c0.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed → sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngPfx = td.ngPfx → td'.ngIdx = td.ngIdx →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfOptPtr dnm')
        (bagAdd td'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel err pad 0#64 0#64 dnm' 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel err pad 0#64 0#64 dnm' 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((ok = true ∧ r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) ∨
       (ok = false ∧ r = 0#64 ∧ err ≠ 0#32)) →
      Q (ok, r, err, ()) m') :
    cCall1 (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k3)
      "lk_expr_map_insert" t5 i32 (rt, pool, stRaw + 40#64, e, tOk, ())
      (fun ins m8 =>
        if ins = 2#32 then
          mTcFailOom (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
            lkSfAccHookMod.fns) k3) tc (fun ec =>
            cDec (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
              lkSfAccHookMod.fns) k3) rt tOk (scopedRecDepthExit tc
              (fun m'' => Q (false, 0#64, ec, ()) m''))) m8
        else scopedRecDepthExit tc (fun m'' => Q (true, tOk, 0#32, ()) m'') m8) m := by
  let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hDec3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hSetErr3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hMapIns3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (v2Obs_fb_lift_mpz_extra 33 rfl)
  let Rrest := bagAdd (v2BagOfOptPtr tOk) (bagAdd (bagSingle td.ngPfx)
    (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag (bagAdd td.c4.bag
      (bagAdd td.s0.bag (bagAdd td.s1.bag Rbase)))))))
  have hBagC0Swap : rcAdd1 (bagAdd td.bag Rbase) tOk = bagAdd td.c0.bag Rrest := by
    funext q; simp only [Rrest, Rbase, LkDecodeTcStateData.bag, rcAdd1, bagAdd, v2BagOfOptPtr,
      htNe, ↓reduceIte, bagSingle]; split <;> omega
  let Fc0 : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    td.c1.mem (H, ext) (stRaw + 64#64) ⋆ td.c2.mem (H, ext) (stRaw + 88#64) ⋆
    td.c3.mem (H, ext) (stRaw + 112#64) ⋆ td.c4.mem (H, ext) (stRaw + 136#64) ⋆
    td.s0.mem (H, ext) (stRaw + 160#64) ⋆ td.s1.mem (H, ext) (stRaw + 184#64) ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆
    sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
    ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout
  have hSplC0 : ∀ q c, ext q = some c → (td.c0.es ≠ 0#64 ∧ q = td.c0.es) ∨
      (∀ mF, Fc0 mF → q ∈ mF) := by
    intro q c hq
    by_cases hqc0 : td.c0.es ≠ 0#64 ∧ q = td.c0.es
    · exact Or.inl hqc0
    · right; intro mF hmF
      rcases hSplit q c hq with ⟨_, hqTc⟩ | hqSt | hqEnv | ⟨hneE, hqEs⟩ | hBuf | hF'
      · rw [hqTc]; exact sep_mem_of_left (by unfold Fc0 sfTcMem at hmF; fperm hmF)
          fun _ => v2Obs_fb2_cell64_mem_base
      · rw [hqSt]; exact sep_mem_of_left (by unfold Fc0 at hmF; fperm hmF)
          fun _ => v2Obs_fb2_cell64_mem_base
      · rw [hqEnv]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
          (ed.mem (H, ext) envRaw ⋆ _) mF)
        rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (v2Obs_fb2_env_base_in_mem hEnv hmE)
      · rw [hqEs]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
          (ed.mem (H, ext) envRaw ⋆ _) mF)
        rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv hneE hmE)
      · have step : ∀ (a : AllocMap) (es : BitVec 64) (tok : Option Nat),
            (if es = 0#64 then a else
              match tok with | some k => AllocMap.insert a es k | none => a) q = some c →
            (es ≠ 0#64 ∧ q = es) ∨ a q = some c := fun _ _ _ h =>
          (v2Obs_fb2_cacheBuf_ins.mp h).imp (fun x => ⟨x.1, x.2.1⟩) And.right
        have hInM : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
            sfSafeExprMapInv (H, ext) d → (d.mem (H, ext) mp ⋆ Rx) mF → d.es ≠ 0#64 →
            q = d.es → q ∈ mF := fun hMd hM hne heq => by
          subst heq; obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp hM
          rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_map_es_in_mem hMd hne hmD)
        have hInP : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
            sfSafeExprPsetInv (H, ext) d → (d.mem (H, ext) mp ⋆ Rx) mF → d.es ≠ 0#64 →
            q = d.es → q ∈ mF := fun hPd hM hne heq => by
          subst heq; obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp hM
          rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_pset_es_in_mem hPd hne hmD)
        unfold v2TcCacheBufs at hBuf
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf
        · exact hInP hTc.2.2.2.2.2.2.2.2.2 (by unfold Fc0 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf
        · exact hInP hTc.2.2.2.2.2.2.2.2.1 (by unfold Fc0 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf
        · exact hInM hTc.2.2.2.2.2.2.2.1 (by unfold Fc0 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf
        · exact hInM hTc.2.2.2.2.2.2.1 (by unfold Fc0 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf
        · exact hInM hTc.2.2.2.2.2.1 (by unfold Fc0 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf
        · exact hInM hTc.2.2.2.2.1 (by unfold Fc0 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with h | hBuf; exact absurd h hqc0
        simp [AllocMap.empty] at hBuf
      · obtain ⟨mF0, _, huF, _, hmF0, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
          (Fout ⋆ _) mF)
        rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hF' mF0 hmF0)
  have heRR : HeapReach H (rcSupp Rrest) e :=
    heapReach_mono_roots
      (fun q hq => by simp only [Rrest, Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR
  have htRR : HeapReach H (rcSupp Rrest) tOk := TwoZoneReach.root (by
    simp only [Rrest, rcSupp, bagAdd, v2BagOfOptPtr, htNe, ↓reduceIte, bagSingle]; omega)
  refine ⟨fun r m8 => ∃ H8 ext8 c0',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd c0'.bag Rrest))) H H8 ∧
      (∀ q c, ext q = some c → q ≠ td.c0.es → ext8 q = some c) ∧
      (∀ q c, ext8 q = some c →
        (c0'.es ≠ 0#64 ∧ q = c0'.es ∧ c0'.tokEs = some c) ∨
        ((td.c0.es ≠ 0#64 → q ≠ td.c0.es) ∧ ext q = some c)) ∧
      sfSafeExprMapInv (H8, ext8) c0' ∧
      v2HeapInv H8 (bagAdd c0'.bag Rrest) ∧
      (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆ c0'.mem (H8, ext8) (stRaw + 40#64) ⋆
        Fc0) m8,
    hMapIns3 (rt, pool, stRaw + 40#64, e, tOk, ()) m _ _
      (v2Obs_fb_mapInsert_v2 (hBagC0Swap ▸ hInv) hTc.2.2.2.1 hSplC0 he htL heRR htRR
        (by unfold LkDecodeTcStateData.mem at hm; dsimp only [Fc0]; fperm hm)
        fun _ H8 ext8 c0' m8 hle8 hKeep8 hExtNew8 _ hMap8 hInv8 hm8 _ =>
          ⟨H8, ext8, c0', hle8, hKeep8, hExtNew8, hMap8, hInv8, hm8⟩), ?_⟩
  rintro ⟨ins, ⟨⟩⟩ m8 ⟨H8, ext8, c0', hle8, hKeep8, hExtNew8, hMap8, hInv8, hm8⟩
  let td8 : LkDecodeTcStateData := { td with c0 := c0' }
  have hle8R : LkHeapLeOn (HeapReach H (rcSupp Rrest)) H H8 :=
    hle8.anti fun _ => heapReach_mono_roots fun x hx => by
      simp only [rcSupp, bagAdd] at hx ⊢; omega
  have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H8 :=
    lkHeapLeOn_reach_trans (hLe0.anti fun _ => heapReach_mono_roots fun x hx => by
      simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega)
      (hle8R.anti fun _ => heapReach_mono_roots fun x hx => by
        simp only [Rrest, Rbase, rcSupp, bagAdd] at hx ⊢; omega)
  have hle08Ng : LkHeapLeOn (HeapReach H0 (rcSupp (bagSingle td.ngPfx))) H0 H8 :=
    lkHeapLeOn_reach_trans (hLe0.anti fun _ => heapReach_mono_roots fun x hx => by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hx ⊢; omega)
      (hle8R.anti fun _ => heapReach_mono_roots fun x hx => by
        simp only [Rrest, rcSupp, bagAdd] at hx ⊢; omega)
  have hKeepNonC0 : ∀ q c, ext q = some c → (∀ mF, Fc0 mF → q ∈ mF) → ext8 q = some c :=
    fun q c hq hInF => by
      by_cases hqc0 : q = td.c0.es
      · subst hqc0
        by_cases h0 : td.c0.es = 0#64
        · exact absurd h0 (scs_ext_some_ne0 (by fperm hm) hq)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm; dsimp only [Fc0]
            fperm hm : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆
              (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Fc0)) m)
          obtain ⟨_, mF, huR, _, _, hmF⟩ := sep_iff.mp hmRest
          have hInC : td.c0.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc.2.2.2.1 h0 hmC
          have hInR : td.c0.es ∈ mRest := by
            rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hInF mF hmF)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
      · exact hKeep8 q c hq hqc0
  have hEnv8 : sfSafeEnvInv (H8, ext8) envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun p => ed.es ≠ 0#64 ∧ p = ed.es) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle8R.anti fun _ => heapReach_mono_roots fun x hx => by
          simp only [Rrest, Rbase, rcSupp, bagAdd] at hx ⊢; omega)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC0 p c hp fun mF hmF => by
          subst heq; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
            (ed.mem (H, ext) envRaw ⋆ _) mF)
          rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv hne hmE))) hInv8.1.1
  have hMapPres : ∀ {d : LkDecodeExprMapData},
      sfSafeExprMapInv (H, ext) d → (∀ q, d.bag q ≤ Rrest q) →
      (∀ mF, Fc0 mF → d.es ≠ 0#64 → d.es ∈ mF) → sfSafeExprMapInv (H8, ext8) d :=
    fun {d} hMd hB hIn => sfSafeExprMapInv_preserve (KeepRaw := fun p => d.es ≠ 0#64 ∧ p = d.es) hMd
      (lkDecodePreservesOn_of_heapLeOn
        (hle8R.anti fun _ => heapReach_mono_roots fun x hx => by
          have := hB x; unfold rcSupp at hx ⊢; omega)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC0 p c hp fun mF hmF => heq ▸ hIn mF hmF hne))
  have hPsetPres : ∀ {d : LkDecodeExprPsetData},
      sfSafeExprPsetInv (H, ext) d → (∀ q, d.bag q ≤ Rrest q) →
      (∀ mF, Fc0 mF → d.es ≠ 0#64 → d.es ∈ mF) → sfSafeExprPsetInv (H8, ext8) d :=
    fun {d} hPd hB hIn => sfSafeExprPsetInv_preserve (KeepRaw := fun p => d.es ≠ 0#64 ∧
      p = d.es) hPd
      (lkDecodePreservesOn_of_heapLeOn
        (hle8R.anti fun _ => heapReach_mono_roots fun x hx => by
          have := hB x; unfold rcSupp at hx ⊢; omega)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC0 p c hp fun mF hmF => heq ▸ hIn mF hmF hne))
  have hInC1 : ∀ mF, Fc0 mF → td.c1.es ≠ 0#64 → td.c1.es ∈ mF := fun mF hmF hne => by
    obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
      (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) mF)
    rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl (v2Obs_fb2_map_es_in_mem hTc.2.2.2.2.1 hne hmD)
  have hInC2 : ∀ mF, Fc0 mF → td.c2.es ≠ 0#64 → td.c2.es ∈ mF := fun mF hmF hne => by
    obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
      (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) mF)
    rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl (v2Obs_fb2_map_es_in_mem hTc.2.2.2.2.2.1 hne hmD)
  have hInC3 : ∀ mF, Fc0 mF → td.c3.es ≠ 0#64 → td.c3.es ∈ mF := fun mF hmF hne => by
    obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
      (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) mF)
    rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl (v2Obs_fb2_map_es_in_mem hTc.2.2.2.2.2.2.1 hne hmD)
  have hInC4 : ∀ mF, Fc0 mF → td.c4.es ≠ 0#64 → td.c4.es ∈ mF := fun mF hmF hne => by
    obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
      (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) mF)
    rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl (v2Obs_fb2_map_es_in_mem hTc.2.2.2.2.2.2.2.1 hne hmD)
  have hInS0 : ∀ mF, Fc0 mF → td.s0.es ≠ 0#64 → td.s0.es ∈ mF := fun mF hmF hne => by
    obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
      (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) mF)
    rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl (v2Obs_fb2_pset_es_in_mem hTc.2.2.2.2.2.2.2.2.1 hne hmD)
  have hInS1 : ∀ mF, Fc0 mF → td.s1.es ≠ 0#64 → td.s1.es ∈ mF := fun mF hmF hne => by
    obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
      (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) mF)
    rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl (v2Obs_fb2_pset_es_in_mem hTc.2.2.2.2.2.2.2.2.2 hne hmD)
  have hTc8 : sfSafeTcInv (H8, ext8) stRaw envRaw td8 :=
    ⟨hTc.1, hTc.2.1,
     (let ⟨nmV, hne, hnmV⟩ := hTc.2.2.1
      ⟨nmV, hne, liveNameIn_mono_on hle8R (heapClosed_reach H _)
        (TwoZoneReach.root (by
          simp only [td8, Rrest, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega))
        hnmV⟩),
     hMap8,
     hMapPres (d := td.c1) hTc.2.2.2.2.1 (fun q => by simp only [Rrest, bagAdd]; omega) hInC1,
     hMapPres (d := td.c2) hTc.2.2.2.2.2.1 (fun q => by simp only [Rrest, bagAdd]; omega) hInC2,
     hMapPres (d := td.c3) hTc.2.2.2.2.2.2.1 (fun q => by simp only [Rrest, bagAdd]; omega) hInC3,
     hMapPres (d := td.c4) hTc.2.2.2.2.2.2.2.1 (fun q => by
       simp only [Rrest, bagAdd]; omega) hInC4,
     hPsetPres (d := td.s0) hTc.2.2.2.2.2.2.2.2.1 (fun q => by
       simp only [Rrest, bagAdd]; omega) hInS0,
     hPsetPres (d := td.s1) hTc.2.2.2.2.2.2.2.2.2 (fun q => by
       simp only [Rrest, bagAdd]; omega) hInS1⟩
  have hDisjC0 : c0'.es ≠ 0#64 →
      (td.c1.es ≠ 0#64 → c0'.es ≠ td.c1.es) ∧ (td.c2.es ≠ 0#64 → c0'.es ≠ td.c2.es) ∧
      (td.c3.es ≠ 0#64 → c0'.es ≠ td.c3.es) ∧ (td.c4.es ≠ 0#64 → c0'.es ≠ td.c4.es) ∧
      (td.s0.es ≠ 0#64 → c0'.es ≠ td.s0.es) ∧ (td.s1.es ≠ 0#64 → c0'.es ≠ td.s1.es) := by
    intro hne0
    obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by fperm hm8 :
      (c0'.mem (H8, ext8) (stRaw + 40#64) ⋆ (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
        Fc0)) m8)
    have hInC : c0'.es ∈ mC := v2Obs_fb2_map_es_in_mem hMap8 hne0 hmC
    obtain ⟨_, mF, huR, _, _, hmF⟩ := sep_iff.mp hmRest
    have hNe : ∀ {es : BitVec 64}, (∀ mX, Fc0 mX → es ≠ 0#64 → es ∈ mX) → es ≠ 0#64 →
        c0'.es ≠ es := fun hIn hne heq => by
      have hInR : c0'.es ∈ mRest := by
        rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
        rw [heq]; exact hIn mF hmF hne
      exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
        (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
    exact ⟨hNe hInC1, hNe hInC2, hNe hInC3, hNe hInC4, hNe hInS0, hNe hInS1⟩
  have hSplit8 : v2ExtFramedSplit ext8 tc stRaw envRaw ed td8 Fout := fun q c hq => by
    rcases hExtNew8 q c hq with hc0 | ⟨hne0, hq0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (scs_cacheBuf_upd_c0 hDisjC0 (Or.inl hc0))))))
    · rcases hSplit q c hq0 with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (scs_cacheBuf_upd_c0 hDisjC0
          (Or.inr ⟨hne0, h5⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  have hKeepM : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64},
      (∀ mF, Fc0 mF → d.es ≠ 0#64 → d.es ∈ mF) →
      ∀ {mx}, d.mem (H, ext) mp mx → d.mem (H8, ext8) mp mx := fun hIn =>
    v2Obs_fb2_map_mem_mono fun c hne hp => hKeepNonC0 _ c hp fun mF hmF => hIn mF hmF hne
  have hKeepP : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64},
      (∀ mF, Fc0 mF → d.es ≠ 0#64 → d.es ∈ mF) →
      ∀ {mx}, d.mem (H, ext) mp mx → d.mem (H8, ext8) mp mx := fun hIn =>
    v2Obs_fb2_pset_mem_mono fun c hne hp => hKeepNonC0 _ c hp fun mF hmF => hIn mF hmF hne
  have hKeepE : ∀ {mx}, ed.mem (H, ext) envRaw mx → ed.mem (H8, ext8) envRaw mx :=
    v2Obs_fb2_env_mem_mono fun c hne hp => hKeepNonC0 ed.es c hp fun mF hmF => by
      obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc0 at hmF; fperm hmF :
        (ed.mem (H, ext) envRaw ⋆ _) mF)
      rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv hne hmE)
  have hm8Full : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) m8 := by
    have h8a := sep_mono (fun _ => hKeepM hInC1)
      (by dsimp only [Fc0] at hm8; fperm hm8 : (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) m8)
    have h8b := sep_mono (fun _ => hKeepM hInC2)
      (by fperm h8a : (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) m8)
    have h8c := sep_mono (fun _ => hKeepM hInC3)
      (by fperm h8b : (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) m8)
    have h8d := sep_mono (fun _ => hKeepM hInC4)
      (by fperm h8c : (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) m8)
    have h8e := sep_mono (fun _ => hKeepP hInS0)
      (by fperm h8d : (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) m8)
    have h8f := sep_mono (fun _ => hKeepP hInS1)
      (by fperm h8e : (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) m8)
    have h8g := sep_mono (fun _ => hKeepE) (by fperm h8f : (ed.mem (H, ext) envRaw ⋆ _) m8)
    unfold td8 LkDecodeTcStateData.mem; fperm h8g
  have hFr8 : ∀ {rdX : BitVec 64} {erX : BitVec 32}, LkExtFramed ext8
      (sfTcMem tc stRaw lh ln lp ds er lps rdX 64#64 fuel erX pad 0#64 0#64 0#64 0#64 nms ⋆
       td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) :=
    fun {rdX erX} => scs_extFramed_of_split_tc hEnv8 hSplit8
  have hInv0z : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr 0#64)
      (bagAdd td8.bag Rbase)) = bagAdd td8.bag Rbase := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hBag8 : bagAdd c0'.bag Rrest = bagAdd (v2BagOfOptPtr tOk)
      (bagAdd (v2BagOfOptPtr 0#64) (bagAdd td8.bag Rbase)) := by
    funext q; simp only [Rrest, Rbase, td8, LkDecodeTcStateData.bag, bagAdd, v2BagOfOptPtr,
      ↓reduceIte, bagEmpty]; omega
  by_cases hins2 : ins = 2#32
  · rw [ite_eq_left hins2]
    refine ⟨fun () m9 =>
        (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
          sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) m9,
      hSetErr3 (tc, 15#32, 0#64, 0#64, 0#64, ()) m8 _ _ (v2Obs_fb2_setErr_zero (by fperm hm8Full)
        fun m9 hm9 => by fperm hm9), ?_⟩
    rintro ⟨⟩ m9 hm9
    refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm9; fperm hm9, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    have hBag8d : bagAdd c0'.bag Rrest = rcAdd1 (bagAdd td8.bag Rbase) tOk := by
      funext q; simp only [Rrest, Rbase, td8, LkDecodeTcStateData.bag, rcAdd1, bagAdd,
        v2BagOfOptPtr, htNe, ↓reduceIte, bagSingle]; split <;> omega
    refine ⟨fun _ m10 => ∃ H10,
        LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd td8.bag Rbase))) H8 H10 ∧
        v2HeapInv H10 (bagAdd td8.bag Rbase) ∧
        (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
          sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) m10,
      hDec3 (rt, tOk, ()) m9 _ _ (v2HeapInv_dec hFr8 (hBag8d ▸ hInv8) (by fperm hm9)
        fun _ H10 m10 hle10 _ hInv10 hm10 => ⟨H10, hle10, hInv10, by fperm hm10⟩), ?_⟩
    rintro _ m10 ⟨H10, hle810, hInv10, hm10⟩
    refine ⟨1#64, _, by unfold sfTcMem at hm10; fperm hm10, fun m11 hm11 => ?_⟩
    dsimp only at hm11; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm11
    have hle010 := lkHeapLeOn_reach_trans hle08 (hle810.anti fun _ => heapReach_mono_roots
      fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega)
    have hle010Ng := lkHeapLeOn_reach_trans hle08Ng (hle810.anti fun _ => heapReach_mono_roots
      fun x hx => by simp only [td8, LkDecodeTcStateData.bag, rcSupp, bagAdd] at hx ⊢; omega)
    have hEnv10 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv8
      (lkDecodePreservesOn_of_heapLeOn (hle810.anti fun _ => heapReach_mono_roots fun x hx => by
        simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) fun _ _ _ hp => hp) hInv10.1.1
    have hTc10 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc8
      (lkDecodePreservesOn_of_heapLeOn (hle810.anti fun _ => heapReach_mono_roots fun x hx => by
        simp only [rcSupp, bagAdd] at hx ⊢; omega) fun _ _ _ hp => hp)
    exact hQ false 0#64 0#64 15#32 H10 ext8 td8 m11 hle010 hle010Ng hKeep8 hSplit8 hEnv10 hTc10
      rfl rfl (hInv0z.symm ▸ hInv10) (scs_extFramed_of_split_tc hEnv10 hSplit8)
      (by have h := scs_swap_tc_env (Ha := H8) (Hb := H10) (by fperm hm11)
          unfold sfTcMem; fperm h)
      (Or.inr ⟨rfl, rfl, by decide⟩)
  · rw [ite_eq_right hins2]
    refine ⟨1#64, _, by unfold sfTcMem at hm8Full; fperm hm8Full, fun m9 hm9 => ?_⟩
    dsimp only at hm9; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm9
    exact hQ true tOk 0#64 0#32 H8 ext8 td8 m9 hle08 hle08Ng hKeep8 hSplit8 hEnv8 hTc8 rfl rfl
      (hBag8 ▸ hInv8) hFr8 (by unfold sfTcMem; fperm hm9)
      (Or.inl ⟨rfl, htNe, rfl, .sort (.succ uE),
        liveExprIn_mono_on hle8R (heapClosed_reach H _) htRR htL⟩)

/-! ## 2. Inner Compiled `lk_tc_check` on `.sort uE` (`0` TC Hyps, `0` Cache Preconds!) -/

private theorem scs_sort_mkSort_step {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k3 : Nat} (hk3 : minFloor + 3 * stepCost ≤ k3) (hmb3 : k3 ≤ maxB)
    {rt pool envRaw stRaw tc e uP lh ln lp0 lp fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {R : Bag} {uE : LkLevel}
    {Freg Fout : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpE}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (he : LiveExprIn H e (.sort uE))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e)
    (huL : LiveLevelIn H uP uE) (hdbU : uE.DepthBounded)
    (huRall : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) uP)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m)
    (hQ : ∀ (ok : Bool) (r dnm' : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
      (∀ q c, ext q = some c → q ≠ td.c0.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed → sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngPfx = td.ngPfx → td'.ngIdx = td.ngIdx →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfOptPtr dnm')
        (bagAdd td'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp0 ds er lp 0#64 64#64 fuel err pad 0#64 0#64 dnm' 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 0#64 64#64 fuel err pad 0#64 0#64 dnm' 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((ok = true ∧ r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) ∨
       (ok = false ∧ r = 0#64 ∧ err ≠ 0#32)) →
      Q (ok, r, err, ()) m') :
    let Γ3 := semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k3
    let onErr := fun (ec : BitVec 32) (m' : Mem 64) =>
      scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m'
    let onErrR := fun (ec : BitVec 32) (m' : Mem 64) => cDec Γ3 rt 1#64 (onErr ec) m'
    let afterR := fun (r : BitVec 64) (m4 : Mem 64) =>
      cCall1 Γ3 "lk_expr_map_insert" t5 i32 (rt, pool, stRaw + 40#64, e, r, ()) (fun ins m5 =>
        if ins = 2#32 then mTcFailOom Γ3 tc (fun ec => cDec Γ3 rt r (onErr ec)) m5
        else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m4
    cInc Γ3 uP (
      cCall1 Γ3 "lk_level_mk_succ" t2 i64 (rt, uP, ()) (fun su =>
        mAdoptExpr Γ3 tc su onErrR (fun suOk =>
          cCall1 Γ3 "lk_expr_mk_sort" t2 i64 (rt, suOk, ()) (fun tRaw =>
            mAdoptExpr Γ3 tc tRaw (fun ec => cDec Γ3 rt 1#64 (onErrR ec))
              (fun tOk => cDec Γ3 rt 1#64 (cDec Γ3 rt 1#64 (afterR tOk))))))) m := by
  let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)
  let Rall := bagAdd td.bag Rbase
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hInc3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hDec3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hSetErr3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hMkSucc3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (v2Obs_fb_lift_lower_extra 10 rfl)
  have hMkSort3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (v2Obs_fb_lift_lower_extra 11 rfl)
  have huNb := reach_to_lvlNb hInv.2 huL huRall
  have hInv0z : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr 0#64) Rall) = Rall := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  -- Step 1: `lk_inc(uP)`
  refine ⟨fun () m1 => LkHeapLeOn (fun _ => True) H (H.incAtN uP 1) ∧
      v2HeapInv (H.incAtN uP 1) (rcAdd1 Rall uP) ∧
      (LkTwoZoneExtInv rt (H.incAtN uP 1) LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m1,
    hInc3 (uP, ()) m _ _ (v2HeapInv_inc hInv (v2_liveLevel_liveObj huL).2 (Or.inr (Or.inr huRall))
      (by fperm hm) fun m1 hSub1 hInv1 hm1 => ⟨hSub1, hInv1, by fperm hm1⟩), ?_⟩
  rintro ⟨⟩ m1 ⟨hSub1, hInv1, hm1⟩
  let H1 := H.incAtN uP 1
  have hle01 : LkHeapLeOn (HeapReach H (rcSupp Rall)) H H1 := hSub1.anti fun _ _ => trivial
  have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hSub1.anti fun _ _ => trivial) fun _ _ _ hp => hp) hInv1.1.1
  have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hSub1.anti fun _ _ => trivial) fun _ _ _ hp => hp)
  have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ Freg ⋆ Fout) m1 := by
    have h := scs_swap_tc_env (Ha := H) (Hb := H1)
      (P0 := LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        Freg ⋆ Fout) (by fperm hm1)
    fperm h
  have hFr1 : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
       td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ Freg ⋆ Fout) :=
    scs_extFramed_of_split_tc hEnv1 hSplit
  have huL1 : LiveLevelIn H1 uP uE := liveLevelIn_mono_on hle01 (heapClosed_reach H _) huRall huL
  -- Step 2: `lk_level_mk_succ(rt, uP)`
  have hBbase1 : LkHeapMpzBoundWfOnReach H1 (rcSupp Rall) :=
    ⟨hInv1.2.1, fun p o a s d ls c hr hp hpay => hInv1.2.2 p o a s d ls c
      (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hr) hp hpay⟩
  have hLive1 : ∀ q, rcSupp Rall q → LkLiveObjAtH H1 q := fun q hq =>
    hInv1.1.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega)
  refine ⟨fun r m2 => ∃ H2,
      LkHeapLeOn (HeapReach H1 (rcSupp Rall)) H1 H2 ∧
      v2HeapInv H2 (if r.1 = 0#64 then Rall else rcAdd1 Rall r.1) ∧
      (r.1 ≠ 0#64 → LiveLevelIn H2 r.1 (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) ∧
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ Freg ⋆ Fout) m2,
    hMkSucc3 (rt, uP, ()) m1 _ _ (lkAlgLe_level_mk_succ hFr1 hInv1.1 huL1 hdbU (by fperm hm1')
      fun su H2 m2 hle12 hAlg2 hm2 hres => by
        have hB2base := lkHeapMpzBoundWfOnReach_of_leOn hAlg2.1 hInv1.1.2.1 hLive1 hBbase1
          (fun _ h => h) hle12 hAlg2.2.2.2.2.1
        have hB2 : LkHeapMpzBoundWfOnReach H2
            (rcSupp (if su = 0#64 then Rall else rcAdd1 Rall su)) := by
          by_cases hs0 : su = 0#64
          · rw [ite_eq_left hs0]; exact hB2base
          · rw [ite_eq_right hs0]
            exact lkHeapMpzBoundWfOnReach_rcAdd1 hB2base
              (liveLevelIn_natsBound_mpzOnReach hAlg2.1 hAlg2.2.2.2.2.1 (hres hs0).2.1 huNb)
        exact ⟨H2, hle12, ⟨hAlg2, hB2⟩, fun hne => ⟨(hres hne).2.1, (hres hne).2.2⟩,
          by fperm hm2⟩), ?_⟩
  rintro ⟨su, ⟨⟩⟩ m2 ⟨H2, hle12, hInv2, hSuRes, hm2⟩
  have hle02 := lkHeapLeOn_reach_trans hle01 hle12
  have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
    (lkDecodePreservesOn_of_heapLeOn (hle12.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ hp => hp) hInv2.1.1
  have hTc2 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
    (lkDecodePreservesOn_of_heapLeOn (hle12.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ hp => hp)
  have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H2, ext) stRaw rt pool envRaw ⋆ ed.mem (H2, ext) envRaw ⋆ Freg ⋆ Fout) m2 := by
    have h := scs_swap_tc_env (Ha := H1) (Hb := H2)
      (P0 := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        Freg ⋆ Fout) (by fperm hm2)
    fperm h
  have hFr2 : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
       td.mem (H2, ext) stRaw rt pool envRaw ⋆ ed.mem (H2, ext) envRaw ⋆ Freg ⋆ Fout) :=
    scs_extFramed_of_split_tc hEnv2 hSplit
  dsimp only [mAdoptExpr]
  by_cases hsu0 : su = 0#64
  · rw [ite_eq_left hsu0]
    rw [ite_eq_left hsu0] at hInv2
    refine ⟨fun () m3 =>
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td.mem (H2, ext) stRaw rt pool envRaw ⋆ ed.mem (H2, ext) envRaw ⋆ Freg ⋆ Fout) m3,
      hSetErr3 (tc, 15#32, 0#64, 0#64, 0#64, ()) m2 _ _ (v2Obs_fb2_setErr_zero (by fperm hm2')
        fun m3 hm3 => by fperm hm3), ?_⟩
    rintro ⟨⟩ m3 hm3
    refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm3; fperm hm3, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    refine ⟨fun _ m4 => m3 = m4, hDec3 (rt, 1#64, ()) m3 _ _
      (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
    rintro _ m4 rfl
    refine ⟨1#64, _, by unfold sfTcMem at hm3; fperm hm3, fun m5 hm5 => ?_⟩
    dsimp only at hm5; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm5
    exact hQ false 0#64 0#64 15#32 H2 ext td m5
      (hle02.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega)
      (hle02.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall, LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)
      (fun _ _ h _ => h) hSplit hEnv2 hTc2 rfl rfl (hInv0z.symm ▸ hInv2)
      (scs_extFramed_of_split_tc hEnv2 hSplit) (by unfold sfTcMem; fperm hm5)
      (Or.inr ⟨rfl, rfl, by decide⟩)
  · rw [ite_eq_right hsu0]
    rw [ite_eq_right hsu0] at hInv2
    obtain ⟨hSuL, hdbSu⟩ := hSuRes hsu0
    -- Step 3: `lk_expr_mk_sort(rt, su)`
    have hBbase2 : LkHeapMpzBoundWfOnReach H2 (rcSupp Rall) :=
      ⟨hInv2.2.1, fun p o a s d ls c hr hp hpay => hInv2.2.2 p o a s d ls c
        (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hr) hp hpay⟩
    have hLive2 : ∀ q, rcSupp Rall q → LkLiveObjAtH H2 q := fun q hq =>
      hInv2.1.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega)
    refine ⟨fun r m3 => ∃ H3,
        LkHeapLeOn (HeapReach H2 (rcSupp Rall)) H2 H3 ∧
        v2HeapInv H3 (if r.1 = 0#64 then Rall else rcAdd1 Rall r.1) ∧
        (r.1 ≠ 0#64 → LiveExprIn H3 r.1 (.sort (.succ uE))) ∧
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td.mem (H2, ext) stRaw rt pool envRaw ⋆ ed.mem (H2, ext) envRaw ⋆ Freg ⋆ Fout) m3,
      hMkSort3 (rt, su, ()) m2 _ _ (lkAlgLe_expr_mk_sort hFr2 hInv2.1 hSuL hdbSu (by fperm hm2')
        fun tRaw H3 m3 hle23 hAlg3 hm3 hres => by
          have hB3base := lkHeapMpzBoundWfOnReach_of_leOn hAlg3.1 hInv2.1.2.1 hLive2 hBbase2
            (fun _ h => h) hle23 hAlg3.2.2.2.2.1
          have hB3 : LkHeapMpzBoundWfOnReach H3
              (rcSupp (if tRaw = 0#64 then Rall else rcAdd1 Rall tRaw)) := by
            by_cases ht0 : tRaw = 0#64
            · rw [ite_eq_left ht0]; exact hB3base
            · rw [ite_eq_right ht0]
              exact lkHeapMpzBoundWfOnReach_rcAdd1 hB3base
                (liveExprIn_natsBound_mpzOnReach hAlg3.1 hAlg3.2.2.2.2.1 (hres ht0).2 trivial huNb)
          exact ⟨H3, hle23, ⟨hAlg3, hB3⟩, fun hne => (hres hne).2, by fperm hm3⟩), ?_⟩
    rintro ⟨tRaw, ⟨⟩⟩ m3 ⟨H3, hle23, hInv3, hTrRes, hm3⟩
    have hle03 := lkHeapLeOn_reach_trans hle02 hle23
    have hEnv3 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv2
      (lkDecodePreservesOn_of_heapLeOn (hle23.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ hp => hp) hInv3.1.1
    have hTc3 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc2
      (lkDecodePreservesOn_of_heapLeOn (hle23.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ hp => hp)
    have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        td.mem (H3, ext) stRaw rt pool envRaw ⋆ ed.mem (H3, ext) envRaw ⋆ Freg ⋆ Fout) m3 := by
      have h := scs_swap_tc_env (Ha := H2) (Hb := H3)
        (P0 := LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          Freg ⋆ Fout) (by fperm hm3)
      fperm h
    dsimp only [mAdoptExpr]
    by_cases ht0 : tRaw = 0#64
    · rw [ite_eq_left ht0]; rw [ite_eq_left ht0] at hInv3
      refine ⟨fun () m4 =>
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
            td.mem (H3, ext) stRaw rt pool envRaw ⋆ ed.mem (H3, ext) envRaw ⋆ Freg ⋆ Fout) m4,
        hSetErr3 (tc, 15#32, 0#64, 0#64, 0#64, ()) m3 _ _ (v2Obs_fb2_setErr_zero (by fperm hm3')
          fun m4 hm4 => by fperm hm4), ?_⟩
      rintro ⟨⟩ m4 hm4
      refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm4; fperm hm4, ?_⟩
      dsimp only; rw [ite_eq_left (by decide)]
      refine ⟨fun _ m5 => m4 = m5, hDec3 (rt, 1#64, ()) m4 _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m5 rfl
      refine ⟨fun _ m6 => m4 = m6, hDec3 (rt, 1#64, ()) m4 _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m6 rfl
      refine ⟨1#64, _, by unfold sfTcMem at hm4; fperm hm4, fun m7 hm7 => ?_⟩
      dsimp only at hm7; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm7
      exact hQ false 0#64 0#64 15#32 H3 ext td m7
        (hle03.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega)
        (hle03.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rall, LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)
        (fun _ _ h _ => h) hSplit hEnv3 hTc3 rfl rfl (hInv0z.symm ▸ hInv3)
        (scs_extFramed_of_split_tc hEnv3 hSplit) (by unfold sfTcMem; fperm hm7)
        (Or.inr ⟨rfl, rfl, by decide⟩)
    · rw [ite_eq_right ht0]; rw [ite_eq_right ht0] at hInv3
      refine ⟨fun _ m4 => m3 = m4, hDec3 (rt, 1#64, ()) m3 _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m4 rfl
      refine ⟨fun _ m5 => m3 = m5, hDec3 (rt, 1#64, ()) m3 _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m5 rfl
      have he3 : LiveExprIn H3 e (.sort uE) :=
        liveExprIn_mono_on hle03 (heapClosed_reach H _)
          (heapReach_mono_roots (fun q hq => by
            simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR) he
      have heR3 : HeapReach H3 (rcSupp Rbase) e :=
        heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hle03.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hx => TwoZoneReach.root hx) e heR
      exact scs_c0_insert api ro hk3 hmb3 hEnv3 hTc3 hle03 hInv3 hSplit ht0 he3 heR3 (hTrRes ht0)
        (by fperm hm3') hQ

private theorem scs_lkTcCheck_sort {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 8 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt pool envRaw stRaw tc e lp lh ln lp0 fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {R : Bag} {uE : LkLevel} {lps : List LkName}
    {Freg Fout : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hrtNe : rt ≠ 0#64)
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (hfuel : 1 ≤ fuel.toNat)
    (he : LiveExprIn H e (.sort uE))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e)
    (hlp : LiveLpsIn H lp lps)
    (hlpR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) lp)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp0 ds er 0#64 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m)
    (hQ : ∀ (r dnm' : BitVec 64) (err : BitVec 32) (fuel' : BitVec 64) (H' : LkHeapMap)
        (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
      (∀ q c, ext q = some c → q ≠ td.c0.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed → sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngPfx = td.ngPfx → td'.ngIdx = td.ngIdx →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfOptPtr dnm')
        (bagAdd td'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp0 ds er 0#64 0#64 64#64 fuel' err pad 0#64 0#64 dnm' 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp0 ds er 0#64 0#64 64#64 fuel' err pad 0#64 0#64 dnm' 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) ∨ (r = 0#64 ∧ err ≠ 0#32)) →
      Q (r, ()) m') :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_check" t3 [i64] (tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)
  let Rall := bagAdd td.bag Rbase
  have hMemLk : lk_tc_check ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_check ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemCore : lean__tc_infer_type_core ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  let k1 := k - stepCost; let k2 := k1 - stepCost; let k3 := k2 - stepCost
  have hDec1 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k1) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hDec3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hHlb3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has)
  have hSync3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv)
  have hMapFind3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (v2Obs_fb_lift_mpz_extra 32 rfl)
  have hSetErr3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hTag3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hGet3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has)
  have hInc3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hChkLvl3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (v2Obs_fb_lift_mpz_extra 12 rfl)
  have heRall : HeapReach H (rcSupp Rall) e :=
    heapReach_mono_roots
      (fun q hq => by simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR
  have hlpRall : HeapReach H (rcSupp Rall) lp :=
    heapReach_mono_roots
      (fun q hq => by simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega) hlpR
  have hInv0 : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr 0#64) Rall) = Rall := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hInvInc : ∀ {p : BitVec 64}, p ≠ 0#64 →
      rcAdd1 Rall p = bagAdd (v2BagOfOptPtr p) (bagAdd (v2BagOfOptPtr 0#64) Rall) :=
    fun {p} hp => by
    funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hp, ↓reduceIte, bagSingle, bagEmpty]
    split <;> omega
  let Ppost (lpV : BitVec 64) : Post tExpE := fun (ok, r, err, ()) m' =>
    ∃ dnm' fuel' H' ext' td',
      LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' ∧
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' ∧
      (∀ q c, ext q = some c → q ≠ td.c0.es → ext' q = some c) ∧
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout ∧
      sfSafeEnvInv (H', ext') envRaw ed ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
      td'.ngPfx = td.ngPfx ∧ td'.ngIdx = td.ngIdx ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfOptPtr dnm')
        (bagAdd td'.bag Rbase))) ∧
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp0 ds er lpV 0#64 64#64 fuel' err pad
           0#64 0#64 dnm' 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lpV 0#64 64#64 fuel' err pad
          0#64 0#64 dnm' 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' ∧
      ((ok = true ∧ r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) ∨
       (ok = false ∧ r = 0#64 ∧ err ≠ 0#32))
  have hFuelNe0 : fuel ≠ 0#64 := fun h0 => by rw [h0] at hfuel; simp at hfuel
  refine api.step (k := k) hMemLk (by omega) (by omega) hmb ?_
  refine lk_tc_check_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Q _ ?_
  refine ⟨stRaw, _, by unfold sfTcMem at hm; fperm hm, rt, _,
    by unfold LkDecodeTcStateData.mem at hm; fperm hm, Ppost 0#64, ?_, ?_⟩
  · refine api.step (k := k1) hMemLean (by omega) (by omega) (by omega) ?_
    refine lean__tc_check_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m (Ppost 0#64) _ ?_
    refine ⟨0#64, _, by unfold sfTcMem at hm; fperm hm, fun m0 hm0 => ?_⟩
    have hm0' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m0 := by
      unfold sfTcMem; fperm hm0
    refine ⟨Ppost lp, api.step (k := k2) hMemCore (by omega) (by omega) (by omega) ?_,
      fun ⟨ok, r, err, ⟨⟩⟩ m' ⟨dnm', fuel', H', ext', td', h1, h2, h3, h4, h5, h6, h7, h8, h9,
        h10, h11, h12⟩ =>
      ⟨lp, LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ cell64 tc stRaw ⋆
          sfLocalCtxMem (tc + 8#64) lh ln lp0 ⋆ cell (t := i32) (tc + 32#64) ds ⋆
          cell (t := i32) (tc + 36#64) er ⋆ cell64 (tc + 48#64) 0#64 ⋆
          cell64 (tc + 56#64) 64#64 ⋆ cell64 (tc + 64#64) fuel' ⋆
          sfKernelDiagMem (tc + 72#64) err pad 0#64 0#64 dnm' ⋆ cell64 (tc + 104#64) 0#64 ⋆
          cell64 (tc + 112#64) nms ⋆ td'.mem (H', ext') stRaw rt pool envRaw ⋆
          ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout,
        by unfold sfTcMem at h11; fperm h11, fun m'' hm'' =>
        ⟨dnm', fuel', H', ext', td', h1, h2, h3, h4, h5, h6, h7, h8, h9,
         scs_extFramed_of_split_tc h5 h4, by unfold sfTcMem; fperm hm'', h12⟩⟩⟩
    refine lean__tc_infer_type_core_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m0 (Ppost lp) _ ?_
    have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0') hInv.1.2.2.2.2.2.1
    obtain ⟨hdrE, RE, hmHdrE⟩ := v2_liveExpr_objDataAt hLh0 he
    refine ⟨fun r m1 => r.1 = 0#32 ∧ m0 = m1,
      hHlb3 (e, ()) m0 _ _ (by
        dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
        exact ⟨hdrE, (LkExpr.sort uE).data, RE, hmHdrE, by
          simp [LkExpr.data, Core.ProofsData.lkDataLooseBVarRange_mkData]⟩), ?_⟩
    rintro ⟨hlb, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
    refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm0'; fperm hm0', ?_⟩
    dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
    refine ⟨0#64, 64#64, fuel, _, by unfold sfTcMem at hm0'; fperm hm0', ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right hFuelNe0]
    intro m2 hm2
    have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64 0#64
          nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m2 := by
      unfold sfTcMem; fperm hm2
    refine ⟨fun () m3 => m2 = m3,
      hSync3 (tc, ()) m2 _ _ (v2Obs_fb2_syncEnv_noop hEnv hVer (by fperm hm2') rfl), ?_⟩
    rintro ⟨⟩ m3 rfl
    refine ⟨stRaw, _, by unfold sfTcMem at hm2'; fperm hm2', pool, _,
      by unfold LkDecodeTcStateData.mem at hm2'; fperm hm2', ?_⟩
    dsimp only [leanTcInferCoreCache]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hBagC0 : ∀ p, td.c0.bag p ≤ Rall p := fun p => by
      dsimp only [Rall, LkDecodeTcStateData.bag]; unfold bagAdd; omega
    refine ⟨fun r m4 => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64 0#64
          nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m4 ∧
        (r.1 = 0#64 ∨ r.1 = 2#64 ∨ ∃ s ∈ td.c0.slots, s.st = 1#32 ∧ s.val = r.1 ∧
          ∃ kE, LiveExprIn H s.key kE ∧ kE.eqv (.sort uE) = true),
      hMapFind3 (rt, pool, stRaw + 40#64, e, ()) m2 _ _ (v2Obs_fb_mapFind_v2 hInv hTc.2.2.2.1
        hBagC0 he heRall (by unfold LkDecodeTcStateData.mem at hm2'; fperm hm2')
        fun hit m4 hm4 hhit => ⟨by unfold LkDecodeTcStateData.mem; fperm hm4, hhit⟩), ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m4 ⟨hm4, hhit⟩
    rcases hhit with rfl | rfl | ⟨s, hs, hst, rfl, kE, _, _⟩
    · -- Cache MISS (`hit = 0#64`)
      rw [ite_eq_right (by decide), ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl)]
      have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv.1.2.2.2.2.2.1
      refine ⟨fun r m5 => r.1 = 3#32 ∧ m4 = m5,
        hTag3 (e, ()) m4 _ _ (liveExprIn_lkObjTagSpec hLh4 he ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      have he0 := he
      rcases he with ⟨uP, hcE, huL, hdbU⟩
      obtain ⟨eU, _, _, hGetU⟩ := v2_ctor_obj_cell64 (rt := rt) hcE (k := 0) (by simp) (by simp)
      refine ⟨fun r m6 => r.1 = uP ∧ m4 = m6,
        hGet3 (e, 0#32, ()) m4 _ _ (hGetU (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨uP', ⟨⟩⟩ m6 ⟨huP, rfl⟩
      dsimp only at huP; rw [huP]
      have huRall : HeapReach H (rcSupp Rall) uP := TwoZoneReach.step heRall eU
      have hLpNe0 : lp ≠ 0#64 := scs_liveLps_ne_zero hlp
      have hFr4 : LkExtFramed ext
          (sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) 0#32 pad
             0#64 0#64 0#64 0#64 nms ⋆
           td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) :=
        scs_extFramed_of_split_tc hEnv hSplit
      refine ⟨fun r m7 => (r.1 = 1#32 ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
              0#64 nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m7) ∨
          (r.1 = 0#32 ∧ ∃ (ec : BitVec 32) (dnm' : BitVec 64) (H7 : LkHeapMap),
            ec ≠ 0#32 ∧ LkHeapLeOn (fun _ => True) H H7 ∧
            v2HeapInv H7 (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr dnm') Rall)) ∧
            (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) ec pad 0#64 0#64 dnm'
                0#64 nms ⋆
              td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m7),
        hChkLvl3 (tc, uP, ()) m4 _ _ ?_, ?_⟩
      · refine ⟨lp, _, by unfold sfTcMem at hm4; fperm hm4, ?_⟩
        rw [ite_eq_right hLpNe0]
        refine ⟨stRaw, rt, pool, _,
          by unfold sfTcMem LkDecodeTcStateData.mem at hm4; fperm hm4,
          hrtNe, H, uE, lps, ext, _, hInv.1.2.2.2.2.1, hInv.1.2.2.2.2.2.1, huL, hlp,
          reach_to_lvlNb hInv.2 huL huRall, scs_reach_to_lpsNb hInv.2 hlp hlpRall,
          hFr4, by fperm hm4, fun undef m7 _ hUndef hm7 => ?_⟩
        dsimp only
        by_cases hu0 : undef = 0#64
        · rw [ite_eq_left hu0]; exact Or.inl ⟨rfl, by fperm hm7⟩
        · rw [ite_eq_right hu0]
          have hSet0 : ∀ (ec : BitVec 32), ec ≠ 0#32 →
              lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m7
                (fun () m8 => (0#32 = 1#32 ∧
                    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                      sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) 0#32 pad
                        0#64 0#64 0#64 0#64 nms ⋆
                      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
                      Freg ⋆ Fout) m8) ∨
                  (0#32 = 0#32 ∧ ∃ (ec' : BitVec 32) (dnm' : BitVec 64) (H7 : LkHeapMap),
                    ec' ≠ 0#32 ∧ LkHeapLeOn (fun _ => True) H H7 ∧
                    v2HeapInv H7 (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr dnm') Rall)) ∧
                    (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
                      sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) ec' pad 0#64
                        0#64 dnm' 0#64 nms ⋆
                      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
                      Freg ⋆ Fout) m8))
                (fun _ _ _ _ => False) := fun ec hec =>
            v2Obs_fb2_setErr_zero (stRaw := stRaw) (lh := lh) (ln := ln) (lp := lp0) (ds := ds)
              (er := er) (lps := lp) (rd := 1#64) (mrd := 64#64) (fuel := fuel - 1#64) (pad := pad)
              (hooks := 0#64) (nms := nms)
              (F := LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout)
              (by fperm hm7) fun m8 hm8 =>
              Or.inr ⟨rfl, ec, 0#64, H, hec, LkHeapLeOn.refl _ H, hInv0.symm ▸ hInv, by fperm hm8⟩
          by_cases hu2 : undef = 2#64
          · rw [ite_eq_left hu2]; exact hSet0 15#32 (by decide)
          · rw [ite_eq_right hu2]
            by_cases hu4 : undef = 4#64
            · rw [ite_eq_left hu4]; exact hSet0 4#32 (by decide)
            · rw [ite_eq_right hu4]
              by_cases hu6 : undef = 6#64
              · rw [ite_eq_left hu6]; exact hSet0 13#32 (by decide)
              · rw [ite_eq_right hu6]
                rcases hUndef hu0 with h | h | h | hsc | ⟨hL, nm, hnmL, hnmNb⟩
                · exact absurd h hu2
                · exact absurd h hu4
                · exact absurd h hu6
                · refine ⟨0#32, pad, 0#64, 0#64, 0#64, _,
                    by unfold sfTcMem sfKernelDiagMem at hm7; unfold lkKernelDiagMem; fperm hm7, ?_⟩
                  rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
                  intro m7a hm7a
                  rw [ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl),
                      ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl),
                      ite_eq_left hu0]
                  dsimp only [lkIncSpec]; rw [ite_eq_left (Or.inr hsc)]
                  unfold lkKernelDiagMem at hm7a
                  rw [show tc + 72#64 + 24#64 = tc + 96#64 by bv_omega] at hm7a
                  refine ⟨0#64, _, by fperm hm7a, fun m8 hm8 => ?_⟩
                  rw [show tc + 96#64 = tc + 72#64 + 24#64 by bv_omega] at hm8
                  have hBag7a : rcAdd1 Rall undef =
                      bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr undef) Rall) := by
                    funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hu0, ↓reduceIte,
                      bagSingle, bagEmpty]; split <;> omega
                  exact Or.inr ⟨rfl, 13#32, undef, H, by decide, LkHeapLeOn.refl _ H,
                    hBag7a ▸ v2HeapInv_add_scalar hInv (Or.inr hsc),
                    by unfold sfTcMem sfKernelDiagMem; fperm hm8⟩
                · -- Non-scalar live name `undef`: `lk_tc_set_err` runs `lk_inc(undef)`!
                  refine ⟨0#32, pad, 0#64, 0#64, 0#64, _,
                    by unfold sfTcMem sfKernelDiagMem at hm7; unfold lkKernelDiagMem; fperm hm7, ?_⟩
                  rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
                  intro m7a hm7a
                  rw [ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl),
                      ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl),
                      ite_eq_left hu0]
                  refine lkAlgLe_inc hInv.1 hL (by fperm hm7a)
                    fun m7b hSub7b hAlg7b hm7b => ?_
                  have hB7b : LkHeapMpzBoundWfOnReach (H.incAtN undef 1)
                      (rcSupp (rcAdd1 Rall undef)) :=
                    lkHeapMpzBoundWfOnReach_rcAdd1
                      (lkHeapMpzBoundWfOnReach_of_leOn hAlg7b.1 hInv.1.2.1 hInv.1.2.2.2.2.2.2.2
                        hInv.2 (fun _ h => h) (hSub7b.anti fun _ _ => trivial) hAlg7b.2.2.2.2.1)
                      (liveNameIn_natsBound_mpzOnReach hAlg7b.1 hAlg7b.2.2.2.2.1
                        (liveNameIn_mono_on hSub7b (fun _ _ _ _ => trivial) trivial hnmL) hnmNb)
                  have hBag7b : rcAdd1 Rall undef =
                      bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr undef) Rall) := by
                    funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hu0, ↓reduceIte,
                      bagSingle, bagEmpty]; split <;> omega
                  unfold lkKernelDiagMem at hm7b
                  rw [show tc + 72#64 + 24#64 = tc + 96#64 by bv_omega] at hm7b
                  refine ⟨0#64, _, by fperm hm7b, fun m8 hm8 => ?_⟩
                  rw [show tc + 96#64 = tc + 72#64 + 24#64 by bv_omega] at hm8
                  exact Or.inr ⟨rfl, 13#32, undef, H.incAtN undef 1, by decide, hSub7b,
                    hBag7b ▸ ⟨hAlg7b, hB7b⟩, by unfold sfTcMem sfKernelDiagMem; fperm hm8⟩
      · rintro ⟨okL, ⟨⟩⟩ m7 (⟨rfl, hm7⟩ | ⟨rfl, ec, dnm', H7, hec, hSub7, hInv7, hm7⟩)
        · rw [ite_eq_right (by decide)]
          exact scs_sort_mkSort_step api ro (by omega) (by omega) hEnv hTc hInv hSplit he0 heR
            huL hdbU huRall hm7
            fun ok r dnm' err H' ext' td' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
              ⟨dnm', fuel - 1#64, H', ext', td', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        · rw [ite_eq_left rfl]
          refine ⟨ec, _, by unfold sfTcMem sfKernelDiagMem at hm7; fperm hm7, ?_⟩
          dsimp only; rw [ite_eq_left hec]
          refine ⟨fun _ m8 => m7 = m8, hDec3 (rt, 1#64, ()) m7 _ _
            (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
          rintro _ m8 rfl
          refine ⟨1#64, _, by unfold sfTcMem at hm7; fperm hm7, fun m9 hm9 => ?_⟩
          dsimp only at hm9; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm9
          have hEnv7 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
            (lkDecodePreservesOn_of_heapLeOn (hSub7.anti fun _ _ => trivial) fun _ _ _ hp => hp)
            hInv7.1.1
          have hTc7 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
            (lkDecodePreservesOn_of_heapLeOn (hSub7.anti fun _ _ => trivial) fun _ _ _ hp => hp)
          exact ⟨dnm', fuel - 1#64, H7, ext, td, hSub7.anti fun _ _ => trivial,
            hSub7.anti fun _ _ => trivial, fun _ _ h _ => h, hSplit, hEnv7, hTc7, rfl, rfl, hInv7,
            scs_extFramed_of_split_tc hEnv7 hSplit,
            by have h := scs_swap_tc_env (Ha := H) (Hb := H7) (by fperm hm9)
               unfold sfTcMem; fperm h,
            Or.inr ⟨rfl, rfl, hec⟩⟩
    · -- Cache OOM (`hit = 2#64`)
      dsimp only; rw [ite_eq_left rfl]
      refine ⟨fun () m5 =>
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) 15#32 pad 0#64 0#64 0#64
              0#64 nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m5,
        hSetErr3 (tc, 15#32, 0#64, 0#64, 0#64, ()) m4 _ _ (v2Obs_fb2_setErr_zero (by fperm hm4)
          fun m5 hm5 => by fperm hm5), ?_⟩
      rintro ⟨⟩ m5 hm5
      refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm5; fperm hm5, ?_⟩
      dsimp only; rw [ite_eq_left (by decide)]
      refine ⟨1#64, _, by unfold sfTcMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
      dsimp only at hm6; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm6
      exact ⟨0#64, fuel - 1#64, H, ext, td, LkHeapLeOn.refl _ H, LkHeapLeOn.refl _ H,
        fun _ _ h _ => h, hSplit, hEnv, hTc, rfl, rfl, hInv0.symm ▸ hInv,
        scs_extFramed_of_split_tc hEnv hSplit, by unfold sfTcMem; fperm hm6,
        Or.inr ⟨rfl, rfl, by decide⟩⟩
    · -- Cache HIT (`hit = s.val`)
      have hneC0 : td.c0.es ≠ 0#64 := fun h0 => by rw [(hTc.2.2.2.1.1 h0).2.2.1] at hs; cases hs
      obtain ⟨_, ⟨vE0, hv0⟩⟩ := (hTc.2.2.2.1.2 hneC0).2.2.2.2.2.2.2.2.2.2 s hs hst
      have hHitNe0 : s.val ≠ 0#64 := liveExprIn_ne_zero hv0
      have hHitNe2 : s.val ≠ 2#64 := v2Obs_fb2_liveExpr_ne_two hLh0 hv0
      rw [ite_eq_right hHitNe2, ite_eq_left hHitNe0]
      have hvR : HeapReach H (rcSupp Rall) s.val := TwoZoneReach.root (by
        have hpos := (v2Obs_fb2_bagOfMapSlots_pos hs hst).2
        have hle := hBagC0 s.val; unfold LkDecodeExprMapData.bag at hle; unfold rcSupp; omega)
      refine ⟨fun () m5 => LkHeapLeOn (fun _ => True) H (H.incAtN s.val 1) ∧
          v2HeapInv (H.incAtN s.val 1) (rcAdd1 Rall s.val) ∧
          (LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp0 ds er lp 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
              0#64 nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m5,
        hInc3 (s.val, ()) m4 _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH hv0)
          (Or.inr (Or.inr hvR)) (by fperm hm4) fun m5 hSub5 hInv5 hm5 =>
            ⟨hSub5, hInv5, by fperm hm5⟩), ?_⟩
      rintro ⟨⟩ m5 ⟨hSub5, hInv5, hm5⟩
      refine ⟨1#64, _, by unfold sfTcMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
      dsimp only at hm6; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm6
      have hEnv5 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn (hSub5.anti fun _ _ => trivial) fun _ _ _ hp => hp)
        hInv5.1.1
      have hTc5 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
        (lkDecodePreservesOn_of_heapLeOn (hSub5.anti fun _ _ => trivial) fun _ _ _ hp => hp)
      exact ⟨0#64, fuel - 1#64, H.incAtN s.val 1, ext, td, hSub5.anti fun _ _ => trivial,
        hSub5.anti fun _ _ => trivial, fun _ _ h _ => h, hSplit, hEnv5, hTc5, rfl, rfl,
        hInvInc hHitNe0 ▸ hInv5, scs_extFramed_of_split_tc hEnv5 hSplit,
        by have h := scs_swap_tc_env (Ha := H) (Hb := H.incAtN s.val 1) (by fperm hm6)
           unfold sfTcMem; fperm h,
        Or.inl ⟨rfl, hHitNe0, rfl, vE0,
          liveExprIn_mono_on (hSub5.anti fun _ _ => trivial) (heapClosed_reach H _) hvR hv0⟩⟩
  · rintro ⟨ok, r, err, ⟨⟩⟩ m' ⟨dnm', fuel', H', ext', td', hle', hleNg', hKeep', hSpl', hEnv',
      hTc', hNgP', hNgI', hInv', hFr', hm', hRes⟩
    rcases hRes with ⟨rfl, hrNe, rfl, rE, hrL⟩ | ⟨rfl, rfl, herrNe⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m'' => m' = m'', hDec1 (rt, 1#64, ()) m' _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m'' rfl
      exact hQ r dnm' 0#32 fuel' H' ext' td' m' hle' hleNg' hKeep' hSpl' hEnv' hTc' hNgP' hNgI'
        hInv' hFr' hm' (Or.inl ⟨hrNe, rfl, rE, hrL⟩)
    · simp only [↓reduceIte]
      refine ⟨err, _, by unfold sfTcMem sfKernelDiagMem at hm'; fperm hm', ?_⟩
      dsimp only; rw [ite_eq_right (fun h => herrNe h.1)]
      exact hQ 0#64 dnm' err fuel' H' ext' td' m' hle' hleNg' hKeep' hSpl' hEnv' hTc' hNgP' hNgI'
        hInv' hFr' hm' (Or.inr ⟨rfl, herrNe⟩)

/-! ## 3. Public `0`-TC-Hyp `lk_v2_ind_tc_check` on `.sort uE`, `v2IndSemS1CheckOnly`, & `Nat` -/

public section

/-- **Unconditional `0`-TC-Hyp Compiled `lk_v2_ind_tc_check` on `.sort uE`
(`v2IndSem_tcCheck_sort_ngPfx_of_canon`):**
steps real compiled `lk_v2_ind_tc_check` on ANY `.sort uE` expression inside
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO TC hypotheses and ZERO cache
preconditions**, proving `v2IndTcPost`, `td'.ngPfx = td.ngPfx`, and `LkHeapLeOn` on `td.ngPfx`! -/
theorem v2IndSem_tcCheck_sort_ngPfx_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st e lp envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {uE : LkLevel} {lps : List LkName}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e (.sort uE))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hlp : LiveLpsIn H lp lps)
    (hlpR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lp) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, e, lp, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        td'.ngPfx = td.ngPfx ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE)) m := by
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.1
  have hAlloc := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  have hMemLk : lk_tc_check ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk8 : minFloor + 8 * stepCost ≤ maxB := by
    have h1 : 8 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  refine ⟨_, hSound (st, e, lp, ()) m _ (fun _ _ _ _ => False) ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcCheckSpec, v2IndTcExprWrapSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te 0#32
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmx; fperm hmx)
          (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
    have h10' := v2Obs_extSplit_dom_eq h10 hDom
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) h10' q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0'⟩
  let Png : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    tdx.ngPfx = td.ngPfx ∧ LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H Hx
  refine ⟨_, v2Obs_fb_allocTc_all5Clean_step_gen (P := Png)
    hAlloc hPre0 (Or.inr ⟨rfl, LkHeapLeOn.refl _ H⟩)
    (fun _ _ hNgEq hLeNg _ _ _ _ _ _ _ => ⟨hNgEq, hLeNg⟩)
    (fun _ _ td1 _ _ _ hle hP => ⟨hP.1, lkHeapLeOn_reach_trans hP.2 (hP.1 ▸ hle.anti fun _ =>
      heapReach_mono_roots fun q hq => by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)⟩)
    (fun H1 td1 m1 hPost1 hPng1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe _ hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        _ hPng1 hInv1 hSplit1 hFr1 hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    have hPost2 : v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 15#32 H H1 ext ext ed td1 lctxN
        rest F m2 := by
      rcases hPost1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
      have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mx →
          (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F m0 → q ∈ m0) → q ∈ mx :=
        fun q mx hmx h0 =>
          v2Obs_fb2_cell32_dom_eq (st + 164#64) 0#32 15#32
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
            (by unfold v2IndTcOuterMem at hmx; fperm hmx)
            (fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem; fperm hm0))
      have h8' := v2Obs_extSplit_dom_eq h8 hDom
      have h1' : LkDecodePreservesReach (H, ext) (H1, ext)
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mF → q ∈ mF) :=
        ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
          (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
            v2Obs_fb2_cell32_dom_eq (st + 164#64) 15#32 0#32
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
              (by unfold v2IndTcOuterMem at hmF; fperm hmF)
              (fun m0 hm0 => hF m0 (by unfold v2IndTcOuterMem; fperm hm0)))))) hr⟩, h1.2⟩
      exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) h8' q c hq mx
          (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm2⟩
    exact ⟨15#32, H1, ext, td1, hPost2, hPng1.1, hPng1.2, fun _ => by decide,
      fun h => absurd rfl h⟩
  · dsimp only; rw [ite_eq_right htcNe]
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    have he1 : LiveExprIn H1 e (.sort uE) := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have heR1 : HeapReach H1 (rcSupp Rbase) e :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hx => TwoZoneReach.root hx) e heR
    have hlp1 : LiveLpsIn H1 lp lps := liveLpsIn_mono_on hle01 (heapClosed_reach H _) hlpR hlp
    have hlpR1 : HeapReach H1 (rcSupp Rbase) lp :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
        (fun _ hx => TwoZoneReach.root hx) lp hlpR
    have hInv1Sw : v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      have hEq : bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr lh) rest))) =
          bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase) := by
        funext q; simp only [Rbase, bagAdd]; omega
      exact hEq ▸ hInv1
    have heR1' : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) rest)))) e :=
      heapReach_mono_roots (fun q hq => by simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR1
    have hlpR1' : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) rest)))) lp :=
      heapReach_mono_roots (fun q hq => by simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) hlpR1
    refine ⟨_, v2Obs_fb2_lift_l2_to_canon (as := [i64, i64, i64]) (bs := [i64])
      (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        lkSfAccHookMod.fns) (minFloor + 8 * stepCost) "lk_tc_check" [i64, i64, i64] [i64] xs m' Q'
        (fun _ _ _ _ => False))
      deps hL2Sub ro hL1Le (List.mem_map_of_mem hMemLk) (by decide) (fun _ _ _ _ h => h)
      (fun xs m' Q' _ hs => deps.hSemPlainXMono _
        (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
        (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
          (api.hbmono _ (minFloor + 8 * stepCost) maxB hk8 _ _ _ _ _ _ _ hs)))
      (tcRaw, e, lp, ()) m1 _ _
      (scs_lkTcCheck_sort (fuel := 128#64) api ro (Nat.le_refl _) hk8 hPre0.1 hEnv1 hTc1 hVer1
        hInv1Sw hSplit1 (by decide) he1 heR1' hlp1 hlpR1' (by fperm hm1)
        fun r dnm' err2 fuel' H2 ext2 td2 m2 hle12 hle12Ng hKeep12 hSplit2 hEnv2 hTc2 hNgP2 hNgI2
          hInv2 hFr2 hm2 hRes2 => ?_),
      fun _ _ h => h⟩
    have hle12B : LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 :=
      hle12.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega
    have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2) Rbase
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨lkDecodePreservesOn_of_heapLeOn hle12B fun q c hK hq => by
        refine hKeep12 q c hq ?_
        by_cases h0 : td1.c0.es = 0#64
        · exact fun heq => scs_ext_some_ne0 (rt := rt) (H := H1) (ext := ext1) (m := m1)
            (R := sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
              td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
              region (tcRaw + 120#64) (tcCap - 120) ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)
            (by fperm hm1) hq (heq.trans h0)
        · intro heq; subst heq
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm1; fperm hm1 :
            (td1.c0.mem (H1, ext1) (stRaw + 40#64) ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
               sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                 0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
               cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
               lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
               td1.c1.mem (H1, ext1) (stRaw + 64#64) ⋆ td1.c2.mem (H1, ext1) (stRaw + 88#64) ⋆
               td1.c3.mem (H1, ext1) (stRaw + 112#64) ⋆ td1.c4.mem (H1, ext1) (stRaw + 136#64) ⋆
               td1.s0.mem (H1, ext1) (stRaw + 160#64) ⋆ td1.s1.mem (H1, ext1) (stRaw + 184#64) ⋆
               cell64 (stRaw + 208#64) td1.envVer ⋆ ed.mem (H1, ext1) envRaw ⋆
               region (tcRaw + 120#64) (tcCap - 120) ⋆
               v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1)
          have hInC : td1.c0.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc1.2.2.2.1 h0 hmC
          have hInR : td1.c0.es ∈ mRest := by
            rcases hK with h | h | h | ⟨hne, h⟩ | hF
            · rw [h]; exact sep_mem_of_left (by unfold sfTcMem at hmRest; fperm hmRest)
                fun _ => v2Obs_fb2_cell64_mem_base
            · rw [h]; exact sep_mem_of_left (by fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [h]; exact sep_mem_of_left (by fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) _)
                fun _ => v2Obs_fb2_env_base_in_mem hEnv1
            · rw [h]; exact sep_mem_of_left (by fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) _)
                fun _ => v2Obs_fb2_env_es_in_mem hEnv1 hne
            · exact sep_mem_of_left (by fperm hmRest :
                (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) _) hF
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl, hle12B⟩
    have hAr2 : v2EnvRecArityOk (H2, ext2) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv1 hAr1 hInv2.1.1 hle12B
    have hPng2 : Png H2 td2 :=
      ⟨hNgP2.trans hPng1.1, lkHeapLeOn_reach_trans hPng1.2 (hPng1.1 ▸ hle12Ng)⟩
    have hBag2 : bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfOptPtr dnm')
        (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr lh) rest))))) =
        bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh 0#64 0#64 dnm')
          (bagAdd td2.bag Rbase)) := by
      funext q; simp only [Rbase, v2BagOfTcTmp, v2BagOfOptPtr, bagAdd, bagEmpty, ↓reduceIte]; omega
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    refine ⟨_, v2Obs_fb_freeTc_post_step_gen (P := Png)
      hFree htcNe hcap120 htcFit hextNone rfl hle01 hPres12 hSplit2 hEnv2 hTc2 hAr2
      (hNgI2 ▸ hNg1) hPre0.2.2.2.2.2.2.2.1 hPng2
      (fun H3 _ _ hle23 hP => ⟨hP.1, lkHeapLeOn_reach_trans hP.2 (hP.1 ▸ hle23.anti fun _ =>
        heapReach_mono_roots fun q hq => by
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)⟩)
      (hBag2 ▸ hInv2) hFr2 hm2
      (fun H3 m3 hle23 hPost3 hPng3 => ?_), fun _ _ h => h⟩
    refine v2Obs_fb2_exprTail_step hErrMap hPost3 hPng3
      (hRes2.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2⟩)
      (fun rOut teOut m4 hPost4 hPng4 h0 hne =>
        ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost4, hPng4.1, hPng4.2, h0, fun hrNe => by
          obtain ⟨rfl, rfl⟩ := hne hrNe
          rcases hRes2 with ⟨_, _, rE, hrL⟩ | ⟨hr0, _⟩
          · exact ⟨rfl, rE, liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr, hrNe, ↓reduceIte, bagSingle]; omega)) hrL⟩
          · exact absurd hr0 hrNe⟩)

/-- **Complete `0`-TC-Hyp Discharge of `v2IndSemS1CheckOnly` for `.sort uE` Inductives
(`v2IndSem_s1CheckOnly_sort_of_canon`):**
unconditionally discharges the ENTIRE `v2IndSemS1CheckOnly` with **ZERO TC hypotheses** whenever
`lkIt.type = .sort uE`, `lkLevelToVLevel lps' uE = some uV`, and `uV.eval v + 2 ≤ 8` across
`v2Obs_okInd1 lps'` (covering `Nat : Type`, `Bool : Type`, `Unit : Type`, `Empty : Type`,
`True : Prop`, `False : Prop`)! -/
theorem v2IndSem_s1CheckOnly_sort_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {declV : LkDecl}
    (hSort : ∀ (lps' : List LkName) (lkIt : LkInductiveType),
      (∃ np', declV = .inductDecl lps' np' [lkIt] false) →
      ∃ (uE : LkLevel) (uV : VLevel), lkIt.type = .sort uE ∧
        lkLevelToVLevel lps' uE = some uV ∧
        ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          uV.eval (fun i => us.getD i 0) + 2 ≤ 8) :
    v2IndSemS1CheckOnly L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv declV := by
  intro lps' lkIt hDecl
  obtain ⟨uE, uV, hTyEq, huL, hBnd⟩ := hSort lps' lkIt hDecl
  refine ⟨fun us hlen hok => by
      rw [hTyEq]; intro u' hu'; rw [huL] at hu'; cases hu'; exact hBnd us hlen hok, ?_⟩
  intro st envRaw stRaw origTy lparams tmpErr H ext ed td rest F m hPre _ _ _ _ hOrig _ _ _ _ _
    _ _ hOrigR hLps hLpsR hTdNg
  rw [hTyEq] at hOrig ⊢
  refine v2Call1_mono (v2IndSem_tcCheck_sort_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128
    hPre hOrig hOrigR hLps hLpsR)
    fun chk m' ⟨te', H', ext', td', hPost, hNgEq, hLeNg, h0, hne⟩ => ?_
  refine ⟨te', H', ext', td', hPost, h0, fun hchk => ?_⟩
  obtain ⟨hte0, hrE⟩ := hne hchk
  have hTdNg' : ∀ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName := by
    intro tdPfxNm' hNm'
    obtain ⟨nm0, _, hNm0⟩ := hPre.2.2.2.2.1.2.2.1
    have hNm0' : LiveNameIn H' td'.ngPfx nm0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm0
    exact (liveNameIn_func hPost.2.2.2.2.2.2.1.1.1 hNm' hNm0') ▸ hTdNg nm0 hNm0
  exact ⟨hte0, hrE, hTdNg', .sort uV, TrExprS.sort huL, fun us hlen hok =>
    ⟨.sort (.succ uV), IsDefEqCastB.sortDF (lkLevelToVLevel_wf huL) (lkLevelToVLevel_wf huL)
      (fun _ => rfl) (by have := hBnd us hlen hok; omega)⟩⟩

/-- **100% `0`-TC-Hyp Full Compiled Stage-1 (`lk_v2_ind_check_type`) on `.sort uE` Inductives
(`v2IndSem_stage1_check_type_sort_zeroTcHyp`):**
discharges `lk_v2_ind_check_type` (`V2IndObsWireSt0` → `v2Stage1CheckOkCastB ∧ V2IndObsWireSt1`)
on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO TC hypotheses**! -/
theorem v2IndSem_stage1_check_type_sort_zeroTcHyp
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {uE : LkLevel} {uV : VLevel} {m0 : Mem 64} {Q0 : Post [i32]}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hTyEq : lkIt.type = .sort uE) (huL : lkLevelToVLevel lps uE = some uV)
    (hBnd : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      uV.eval (fun i => us.getD i 0) + 2 ≤ 8)
    (hSt0 : V2IndObsWireSt0 env lkenv rt pool st lps lkIt m0)
    (hQ0 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl,
          v2Stage1CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            lkIt params indices resLvl (v2Obs_okInd1 lps) ∧
          V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl
            (v2Obs_okInd1 lps) m1))
      (fun _ _ _ _ => False) :=
  v2IndSem_stage1_check_type_direct (declV := .inductDecl lps 0 [lkIt] false) deps api hL2Sub ro
    hL1Le hB128 hL1Wf hSemM hSemA S hConst ⟨0, rfl⟩
    (v2IndSem_s1CheckOnly_sort_of_canon deps api hL2Sub ro rt pool hL1Le hB128
      fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨uE, uV, hTyEq, huL, hBnd⟩)
    hSt0 hQ0

/-- **100% `0`-TC-Hyp Full Compiled Stage-1 (`lk_v2_ind_check_type`) on `Nat : Type`
(`v2IndSem_stage1_check_type_nat_zeroTcHyp`):**
unconditionally discharges full compiled Stage-1 (`V2IndObsWireSt0` → `v2Stage1CheckOkCastB ∧
V2IndObsWireSt1`) on `v2ObsNatLkIt` (`Nat : Type`) inside real compiled `sfV2IndCanonPreEnv` with
**ZERO TC hypotheses**! -/
theorem v2IndSem_stage1_check_type_nat_zeroTcHyp
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {m0 : Mem 64} {Q0 : Post [i32]}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hSt0 : V2IndObsWireSt0 env lkenv rt pool st [] v2ObsNatLkIt m0)
    (hQ0 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl,
          v2Stage1CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv []
            v2ObsNatLkIt params indices resLvl (v2Obs_okInd1 []) ∧
          V2IndObsWireSt1 env lkenv rt pool st [] v2ObsNatLkIt params indices resLvl
            (v2Obs_okInd1 []) m1))
      (fun _ _ _ _ => False) :=
  v2IndSem_stage1_check_type_sort_zeroTcHyp deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    S hConst rfl rfl (fun _ _ _ => by simp [VLevel.eval]) hSt0 hQ0

end

#assert_std3 v2IndSem_tcCheck_sort_ngPfx_of_canon
#assert_std3 v2IndSem_s1CheckOnly_sort_of_canon
#assert_std3 v2IndSem_stage1_check_type_sort_zeroTcHyp
#assert_std3 v2IndSem_stage1_check_type_nat_zeroTcHyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseSortCheck
