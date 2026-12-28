/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePos
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Compiled WHNF-Inert & Stage-3 Positivity WHNF
  (`SingleFile/UnivV2IndObsFieldBridgeWhnf2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_whnfInert_of_canon`:** unconditionally discharges `v2ObsWhnfInertSpec rt pool` on real
   compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for ALL `4` WHNF-inert families
   (easy tags `bvar`/`mvar`/`sort`/`forallE`/`lit`, non-let `.fvar`, `.lam`/non-def `.const`, and
   non-def/rec/quot/nat `.app`), with **ZERO semantic TC hypotheses**!
2. **`v2ObsWhnfPosInertSpec` & `v2Obs_whnfPosInert_of_canon`:** unconditionally discharge
   Stage-3 `lk_v2_ind_tc_whnf` positivity reflection on WHNF-inert fields (given `TrExprS`
   determinism and the pure-data `v2ObsWhnfInert ∧ v2ObsLctxAllCdecl ∧ v2ObsTcCachesReady`
   precondition) with **ZERO `hNonEasy`**!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeWhnf2 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.State TypeChecker.LocalCtxProofs TypeChecker.Whnf TypeChecker.Engine
  TypeChecker.EngineProofs TypeChecker.EngineWpState TypeChecker.EngineWpCore
  TypeChecker.EngineWpCore2 TypeChecker.EngineWpFullRec
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcDefEqDeltaWpBase (lkExprTag liveExprIn_lkObjTagSpec lkExprAppDecomp)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp liveExprIn_ne_zero liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsDischargePos
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeWhnf
open UnivV2IndObsFieldBridgeWhnf2a
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

private theorem fb2_extFramed_of_split_tc {ext : AllocMap} {tc stRaw rt pool envRaw : BitVec 64}
    {lh ln lp lps rd md fuel nms : BitVec 64} {ds er err pad : BitVec 32}
    {H : LkHeapMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Freg Fout : Mem 64 → Prop}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout) :
    LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps rd md fuel err pad 0#64 0#64 0#64 0#64 nms ⋆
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

private theorem fb2_ext_some_ne0 {rt p : BitVec 64} {c : Nat} {H : LkHeapMap} {ext : AllocMap}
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
        rcases hmr with ⟨_, hawf, hliveEq, _⟩
        rw [← hliveEq] at hrl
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

private theorem fb2_tc_env_mem_swap {HA HB : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {ed : LkDecodeEnvData}
    {G : Mem 64 → Prop} {mx : Mem 64}
    (h : (td.mem (HA, ext) stRaw rt pool envRaw ⋆ ed.mem (HA, ext) envRaw ⋆ G) mx) :
    (td.mem (HB, ext) stRaw rt pool envRaw ⋆ ed.mem (HB, ext) envRaw ⋆ G) mx := by
  have h1 := sep_mono (P := td.mem (HA, ext) stRaw rt pool envRaw)
    (P' := td.mem (HB, ext) stRaw rt pool envRaw)
    (fun _ hx => v2Obs_fb2_td_mem_mono (HA := HA) (HB := HB) (fun _ _ _ _ hp => hp) hx)
    (by fperm h : (td.mem (HA, ext) stRaw rt pool envRaw ⋆ (ed.mem (HA, ext) envRaw ⋆ G)) mx)
  have h2 := sep_mono (P := ed.mem (HA, ext) envRaw) (P' := ed.mem (HB, ext) envRaw)
    (fun _ hx => v2Obs_fb2_env_mem_mono (HA := HA) (HB := HB) (fun _ _ hp => hp) hx)
    (by fperm h1 : (ed.mem (HA, ext) envRaw ⋆ (td.mem (HB, ext) stRaw rt pool envRaw ⋆ G)) mx)
  fperm h2

private theorem fb2_whnfInert_back {H5 H8 : LkHeapMap} {ed : LkDecodeEnvData} {Rrest : Bag}
    (hle : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed.bag Rrest))) H5 H8)
    {eX : LkExpr} (hIn8 : v2ObsWhnfInert H8 ed eX) : v2ObsWhnfInert H5 ed eX := by
  have hSlot5 : ∀ {s : LkEnvSlot}, s ∈ ed.slots → (s.state &&& 3#64) = 1#64 →
      (∀ nm, LiveNameIn H5 s.name nm → LiveNameIn H8 s.name nm) ∧
      (∀ ci, LiveCInfoIn H5 s.cinfo ci → LiveCInfoIn H8 s.cinfo ci) := by
    intro s hs hst
    have ⟨hbn, hbc⟩ : 0 < bagOfEnvSlots ed.slots s.name ∧ 0 < bagOfEnvSlots ed.slots s.cinfo := by
      generalize ed.slots = ss at hs
      induction ss with
      | nil => cases hs
      | cons x xs ih =>
        dsimp only [bagOfEnvSlots]
        rcases List.mem_cons.mp hs with rfl | htl
        · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
        · by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; have ⟨a, b⟩ := ih htl; unfold bagAdd; omega
          · rw [ite_eq_right hx]; exact ih htl
    exact ⟨fun nm h => liveNameIn_mono_on hle (heapClosed_reach H5 _)
        (TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)) h,
      fun ci h => liveCInfoIn_mono_on hle (heapClosed_reach H5 _)
        (TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)) h⟩
  cases eX with
  | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => trivial
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn8
  | const nm _ =>
    exact fun s hs hst hnm ci hci =>
      hIn8 s hs hst ((hSlot5 hs hst).1 nm hnm) ci ((hSlot5 hs hst).2 ci hci)
  | app f a =>
    dsimp only [v2ObsWhnfInert] at hIn8 ⊢
    cases hhd : (lkExprAppDecomp (.app f a)).1 with
    | const nm _ =>
      rw [hhd] at hIn8
      exact ⟨hIn8.1, hIn8.2.1, fun s hs hst hnm ci hci =>
        hIn8.2.2 s hs hst ((hSlot5 hs hst).1 nm hnm) ci ((hSlot5 hs hst).2 ci hci)⟩
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      rw [hhd] at hIn8; exact hIn8

private theorem fb2_c3_mem_rebuild {H5 H8 : LkHeapMap} {ext ext8 : AllocMap}
    {rt pool envRaw stRaw tc lh ln lp lps fuel nms : BitVec 64} {ds er pad : BitVec 32}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {c3' : LkDecodeExprMapData}
    {Freg Fout : Mem 64 → Prop} {m8 : Mem 64}
    (hEnv5 : sfSafeEnvInv (H5, ext) envRaw ed)
    (hKeepNonC3 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ q c, ext q = some c → (∀ mF, Fc3 mF → q ∈ mF) → ext8 q = some c)
    (hInC0 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc3 mF → td.c0.es ≠ 0#64 → td.c0.es ∈ mF)
    (hInC1 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc3 mF → td.c1.es ≠ 0#64 → td.c1.es ∈ mF)
    (hInC2 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc3 mF → td.c2.es ≠ 0#64 → td.c2.es ∈ mF)
    (hInC4 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc3 mF → td.c4.es ≠ 0#64 → td.c4.es ∈ mF)
    (hInS0 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc3 mF → td.s0.es ≠ 0#64 → td.s0.es ∈ mF)
    (hInS1 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc3 mF → td.s1.es ≠ 0#64 → td.s1.es ∈ mF)
    (hm8 :
      let Fc3 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
        td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
      (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆ c3'.mem (H8, ext8) (stRaw + 112#64) ⋆ Fc3)
        m8) :
    (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      ({ td with c3 := c3' }).mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆
      Freg ⋆ Fout) m8 := by
  let Fc3 : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
    td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
    td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆
    sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
    ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
  have hKeepM : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64},
      (∀ mF, Fc3 mF → d.es ≠ 0#64 → d.es ∈ mF) →
      ∀ {mx}, d.mem (H5, ext) mp mx → d.mem (H8, ext8) mp mx := fun hIn =>
    v2Obs_fb2_map_mem_mono fun c hne hp => hKeepNonC3 _ c hp fun mF hmF => hIn mF hmF hne
  have hKeepP : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64},
      (∀ mF, Fc3 mF → d.es ≠ 0#64 → d.es ∈ mF) →
      ∀ {mx}, d.mem (H5, ext) mp mx → d.mem (H8, ext8) mp mx := fun hIn =>
    v2Obs_fb2_pset_mem_mono fun c hne hp => hKeepNonC3 _ c hp fun mF hmF => hIn mF hmF hne
  have hKeepE : ∀ {mx}, ed.mem (H5, ext) envRaw mx → ed.mem (H8, ext8) envRaw mx :=
    v2Obs_fb2_env_mem_mono fun c hne hp => hKeepNonC3 ed.es c hp fun mF hmF => by
      obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by fperm hmF :
        (ed.mem (H5, ext) envRaw ⋆ _) mF)
      rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv5 hne hmE)
  have h8a := sep_mono (fun _ => hKeepM hInC0)
    (by dsimp only at hm8; fperm hm8 : (td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ _) m8)
  have h8b := sep_mono (fun _ => hKeepM hInC1)
    (by fperm h8a : (td.c1.mem (H5, ext) (stRaw + 64#64) ⋆ _) m8)
  have h8c := sep_mono (fun _ => hKeepM hInC2)
    (by fperm h8b : (td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ _) m8)
  have h8d := sep_mono (fun _ => hKeepM hInC4)
    (by fperm h8c : (td.c4.mem (H5, ext) (stRaw + 136#64) ⋆ _) m8)
  have h8e := sep_mono (fun _ => hKeepP hInS0)
    (by fperm h8d : (td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ _) m8)
  have h8f := sep_mono (fun _ => hKeepP hInS1)
    (by fperm h8e : (td.s1.mem (H5, ext) (stRaw + 184#64) ⋆ _) m8)
  have h8g := sep_mono (fun _ => hKeepE) (by fperm h8f : (ed.mem (H5, ext) envRaw ⋆ _) m8)
  unfold LkDecodeTcStateData.mem; fperm h8g

/-- Cache-preservation relation across a WHNF-inert `lk_tc_whnf` step: `c0`, `c1`, `c2`, `c4`,
`s0`, `s1` are untouched (with heap preserved on all non-`c3` cache roots), and every occupied
`c3` slot either came from `td.c3` or maps `kE' ↦ vE'` with `kE'.eqv vE' = true`. -/
@[expose] public def v2ObsWhnfTdPres (eE : LkExpr) (H H' : LkHeapMap)
    (td td' : LkDecodeTcStateData) : Prop :=
  td'.c0 = td.c0 ∧ td'.c1 = td.c1 ∧ td'.c2 = td.c2 ∧ td'.c4 = td.c4 ∧
  td'.s0 = td.s0 ∧ td'.s1 = td.s1 ∧ td'.ngPfx = td.ngPfx ∧ td'.ngIdx = td.ngIdx ∧
  LkHeapLeOn (HeapReach H (rcSupp { td with c3 := LkDecodeExprMapData.empty }.bag)) H H' ∧
  ∀ s ∈ td'.c3.slots, s.st = 1#32 →
    (∃ s0 ∈ td.c3.slots, s0.st = 1#32 ∧ s.key = s0.key ∧ s.val = s0.val ∧
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr s0.key) (v2BagOfOptPtr s0.val))))
        H H') ∨
    (∃ kE' vE', LiveExprIn H' s.key kE' ∧ LiveExprIn H' s.val vE' ∧
      kE'.eqv vE' = true ∧ eE.eqv vE' = true)

private abbrev fb2WhnfTdPres := v2ObsWhnfTdPres

private theorem fb2_slot_bag_sub {slots : List LkExprMapSlot} {s : LkExprMapSlot} {q : BitVec 64}
    (hs : s ∈ slots) (hst : s.st = 1#32)
    (hq : 0 < bagAdd (v2BagOfOptPtr s.key) (v2BagOfOptPtr s.val) q) :
    0 < bagOfExprMapSlots slots q := by
  have hpos := v2Obs_fb2_bagOfMapSlots_pos hs hst
  by_cases hk : q = s.key
  · subst hk; exact hpos.1
  · by_cases hv : q = s.val
    · subst hv; exact hpos.2
    · exfalso
      simp only [bagAdd, v2BagOfOptPtr] at hq
      have h1 : (if s.key = 0#64 then bagEmpty else bagSingle s.key) q = 0 := by
        split <;> simp [bagEmpty, bagSingle, hk]
      have h2 : (if s.val = 0#64 then bagEmpty else bagSingle s.val) q = 0 := by
        split <;> simp [bagEmpty, bagSingle, hv]
      omega

private theorem fb2_tdPres_of_same {eE : LkExpr} {H H' : LkHeapMap}
    {td : LkDecodeTcStateData} {R : Bag}
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag R))) H H') :
    fb2WhnfTdPres eE H H' td td := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, LkDecodeExprMapData.empty,
        bagOfExprMapSlots, bagEmpty, rcSupp, bagAdd] at hq ⊢; omega,
    fun s hs hst => Or.inl ⟨s, hs, hst, rfl, rfl, hle.anti fun _ => heapReach_mono_roots fun q hq =>
      by
        have h1 := fb2_slot_bag_sub hs hst hq
        simp only [LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, rcSupp, bagAdd] at hq ⊢
        omega⟩⟩

private theorem fb2_cachesOk_of_tdPres {eE : LkExpr} {H H' : LkHeapMap} {ext : AllocMap}
    {envRaw stRaw lh : BitVec 64} {ed : LkDecodeEnvData} {td td' : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hWf' : LkHeapWf H')
    (hleB : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H')
    (hPres : fb2WhnfTdPres eE H H' td td')
    (hOk : v2ObsTcCachesOk H ed lctxN td) : v2ObsTcCachesOk H' ed lctxN td' := by
  obtain ⟨_, hc1Eq, hc2Eq, _, _, _, _, _, hle12, hc3P⟩ := hPres
  let tdNoC3 := { td with c3 := LkDecodeExprMapData.empty }
  let Rall := bagAdd tdNoC3.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))
  have hleAll : LkHeapLeOn (HeapReach H (rcSupp Rall)) H H' := by
    have hSp : ∀ p, HeapReach H (rcSupp Rall) p →
        HeapReach H (rcSupp tdNoC3.bag) p ∨
        HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) p := by
      intro p hp; induction hp with
      | @root q hq =>
        simp only [Rall, rcSupp, bagAdd] at hq ⊢
        by_cases h1 : 0 < tdNoC3.bag q
        · exact Or.inl (TwoZoneReach.root h1)
        · exact Or.inr (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega))
      | step _ he ih =>
        exact ih.imp (fun h => TwoZoneReach.step h he) (fun h => TwoZoneReach.step h he)
    intro p o hp ho
    rcases hSp p hp with h1 | h2
    · exact hle12 p o h1 ho
    · exact hleB p o h2 ho
  have hNoC3 : v2ObsTcCachesOk H' ed lctxN tdNoC3 :=
    v2Obs_tcCachesOk_mono (envRaw := envRaw) (stRaw := stRaw) (R := R)
      ⟨hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1,
       ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩,
       hTc.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2⟩
      hLctx hWf' hleAll ⟨hOk.1, (fun _ hs => nomatch hs), hOk.2.2⟩
  refine ⟨hc2Eq ▸ hNoC3.1, fun s hs hst kE hk' hIn' => ?_, hc1Eq ▸ hNoC3.2.2⟩
  rcases hc3P s hs hst with ⟨s0, hs0, hst0, hkEq, hvEq, hleS⟩ | ⟨kE', vE', hkE', hvE', hEqv', _⟩
  · have hne : td.c3.es ≠ 0#64 := fun h0 => by rw [(hTc.2.2.2.2.2.2.1.1 h0).2.2.1] at hs0; cases hs0
    obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hTc.2.2.2.2.2.2.1.2 hne).2.2.2.2.2.2.2.2.2.2 s0 hs0 hst0
    have hRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr s0.key) (v2BagOfOptPtr s0.val)))
        s0.key := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, liveExprIn_ne_zero hk0, ↓reduceIte, bagSingle]
      omega)
    have hRv : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr s0.key) (v2BagOfOptPtr s0.val)))
        s0.val := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, liveExprIn_ne_zero hv0, ↓reduceIte, bagSingle]
      omega)
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hleS (heapClosed_reach H _) hRk hk0)
      (hkEq ▸ hk')
    subst hEq
    obtain ⟨vE, hv, hEqv⟩ := hOk.2.1 s0 hs0 hst0 k0 hk0
      (fb2_whnfInert_back (Rrest := bagAdd (v2BagOfOptPtr lh) R) hleB hIn')
    exact ⟨vE, hvEq ▸ liveExprIn_mono_on hleS (heapClosed_reach H _) hRv hv, hEqv⟩
  · have hEq := liveExprIn_func hWf' hk' hkE'; subst hEq
    exact ⟨vE', hvE', hEqv'⟩

private theorem fb2_cachesNoLet_of_tdPres {eE : LkExpr} {H H' : LkHeapMap} {ext : AllocMap}
    {envRaw stRaw : BitVec 64} {td td' : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hWf' : LkHeapWf H')
    (hNoLetE : v2ObsExprNoLet eE = true)
    (hPres : fb2WhnfTdPres eE H H' td td')
    (hOk : v2ObsTcCachesNoLet H td) : v2ObsTcCachesNoLet H' td' := by
  obtain ⟨hc0Eq, hc1Eq, hc2Eq, hc4Eq, _, _, _, _, hle12, hc3P⟩ := hPres
  let tdNoC3 := { td with c3 := LkDecodeExprMapData.empty }
  have hNoC3 : v2ObsTcCachesNoLet H' tdNoC3 :=
    v2Obs_tcCachesNoLet_mono (envRaw := envRaw) (stRaw := stRaw) (R := bagEmpty)
      ⟨hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1,
       ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩,
       hTc.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2⟩
      hWf'
      (hle12.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
      ⟨hOk.1, hOk.2.1, hOk.2.2.1, (fun _ hs => nomatch hs), hOk.2.2.2.2⟩
  refine ⟨hc0Eq ▸ hNoC3.1, hc1Eq ▸ hNoC3.2.1, hc2Eq ▸ hNoC3.2.2.1, fun s hs hst vE hv' => ?_,
    hc4Eq ▸ hNoC3.2.2.2.2⟩
  rcases hc3P s hs hst with ⟨s0, hs0, hst0, _, hvEq, hleS⟩ | ⟨_, vE', _, hvE', _, hEqvE⟩
  · have hne : td.c3.es ≠ 0#64 := fun h0 => by rw [(hTc.2.2.2.2.2.2.1.1 h0).2.2.1] at hs0; cases hs0
    obtain ⟨_, ⟨v0, hv0⟩⟩ := (hTc.2.2.2.2.2.2.1.2 hne).2.2.2.2.2.2.2.2.2.2 s0 hs0 hst0
    have hRv : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr s0.key) (v2BagOfOptPtr s0.val)))
        s0.val := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, liveExprIn_ne_zero hv0, ↓reduceIte, bagSingle]
      omega)
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hleS (heapClosed_reach H _) hRv hv0)
      (hvEq ▸ hv')
    exact hEq ▸ hOk.2.2.2.1 s0 hs0 hst0 v0 hv0
  · have hEq := liveExprIn_func hWf' hvE' hv'
    exact hEq ▸ v2Obs_exprNoLet_of_eqv hEqvE hNoLetE

private theorem fb2_tdPres_of_c3_insert {H H5 H8 : LkHeapMap} {td : LkDecodeTcStateData}
    {c3' : LkDecodeExprMapData} {ed : LkDecodeEnvData} {lh t1 : BitVec 64} {R Rrest5 : Bag}
    {eE t1E : LkExpr}
    (hle05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R))))) H H5)
    (hle58 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd c3'.bag Rrest5))) H5 H8)
    (hSubNoC3 : ∀ q, { td with c3 := LkDecodeExprMapData.empty }.bag q ≤ Rrest5 q)
    (ht1L : LiveExprIn H5 t1 t1E) (ht1Eqv : eE.eqv t1E = true)
    (ht1R5 : HeapReach H5 (rcSupp Rrest5) t1)
    (hProv8 : ∀ s ∈ c3'.slots, s.st = 1#32 →
      (∃ s0 ∈ td.c3.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) ∨
      (s.val = t1 ∧ ∃ kE', LiveExprIn H8 s.key kE' ∧ kE'.eqv eE = true)) :
    ∀ {H9 : LkHeapMap} {R9 : Bag},
      LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd ({ td with c3 := c3' } : LkDecodeTcStateData).bag
        R9))) H8 H9 →
      fb2WhnfTdPres eE H H9 td { td with c3 := c3' } := by
  have hle58R : LkHeapLeOn (HeapReach H5 (rcSupp Rrest5)) H5 H8 :=
    hle58.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hTdPres8 : fb2WhnfTdPres eE H H8 td { td with c3 := c3' } := by
    have hle12_08 : LkHeapLeOn (HeapReach H (rcSupp
        { td with c3 := LkDecodeExprMapData.empty }.bag)) H H8 :=
      lkHeapLeOn_reach_trans
        (hle05.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, LkDecodeExprMapData.empty,
            bagOfExprMapSlots, bagEmpty, rcSupp, bagAdd] at hq ⊢; omega)
        (hle58R.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSubNoC3 q; simp only [rcSupp] at hq ⊢; omega)
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hle12_08, fun s hs hst => ?_⟩
    rcases hProv8 s hs hst with ⟨s0, hs0, hst0, hkEq, hvEq⟩ | ⟨hvEq, kE', hk8', hEqv'⟩
    · left; refine ⟨s0, hs0, hst0, hkEq.symm, hvEq.symm, ?_⟩
      exact lkHeapLeOn_reach_trans
        (hle05.anti fun _ => heapReach_mono_roots fun q hq => by
          have h1 := fb2_slot_bag_sub hs0 hst0 hq
          simp only [LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, rcSupp, bagAdd] at hq ⊢
          omega)
        (hle58.anti fun _ => heapReach_mono_roots fun q hq => by
          have h1 := fb2_slot_bag_sub (slots := c3'.slots) hs hst (hkEq ▸ hvEq ▸ hq)
          simp only [LkDecodeExprMapData.bag, rcSupp, bagAdd] at hq ⊢; omega)
    · exact Or.inr ⟨kE', t1E, hk8', hvEq ▸ liveExprIn_mono_on hle58R (heapClosed_reach H5 _)
        ht1R5 ht1L, v2Obs_eqv_trans hEqv' ht1Eqv, ht1Eqv⟩
  intro H9 R9 hle89
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    lkHeapLeOn_reach_trans hTdPres8.2.2.2.2.2.2.2.2.1 (hle89.anti fun _ => heapReach_mono_roots
      fun q hq => by
      simp only [LkDecodeTcStateData.bag, LkDecodeExprMapData.bag,
        LkDecodeExprMapData.empty, bagOfExprMapSlots, bagEmpty, rcSupp, bagAdd] at hq ⊢; omega),
    fun s hs hst => ?_⟩
  have hleS89 : LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd (v2BagOfOptPtr s.key)
      (v2BagOfOptPtr s.val)))) H8 H9 := hle89.anti fun _ => heapReach_mono_roots fun q hq => by
    have h1 := fb2_slot_bag_sub hs hst hq
    dsimp only at h1
    simp only [LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, rcSupp, bagAdd] at hq ⊢; omega
  rcases hTdPres8.2.2.2.2.2.2.2.2.2 s hs hst with ⟨s0, hs0, hst0, hkEq, hvEq, hleS⟩ |
    ⟨kE', vE', hk8', hv8', hEqv', hEqvE⟩
  · exact Or.inl ⟨s0, hs0, hst0, hkEq, hvEq, lkHeapLeOn_reach_trans hleS (hkEq ▸ hvEq ▸ hleS89)⟩
  · exact Or.inr ⟨kE', vE',
      liveExprIn_mono_on hleS89 (heapClosed_reach H8 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, liveExprIn_ne_zero hk8', ↓reduceIte, bagSingle]
        omega)) hk8',
      liveExprIn_mono_on hleS89 (heapClosed_reach H8 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, liveExprIn_ne_zero hv8', ↓reduceIte, bagSingle]
        omega)) hv8', hEqv', hEqvE⟩

private theorem fb2_whnf_c3_insert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k2 : Nat} (hk2 : minFloor + 3 * stepCost ≤ k2) (hmb2 : k2 ≤ maxB)
    {rt pool envRaw stRaw tc e t1 lh ln lp lps fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H H5 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {R : Bag} {eE t1E : LkExpr}
    {Freg Fout : Mem 64 → Prop} {m5 : Mem 64} {Q : Post tExpE}
    (hEnv5 : sfSafeEnvInv (H5, ext) envRaw ed) (hTc5 : sfSafeTcInv (H5, ext) stRaw envRaw td)
    (hCok5 : v2ObsTcWhnfOk H5 ed td)
    (hle05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R))))) H H5)
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (he0 : e ≠ 0#64) (ht1Ne : t1 ≠ 0#64)
    (he5 : LiveExprIn H5 e eE) (ht1L : LiveExprIn H5 t1 t1E) (ht1Eqv : eE.eqv t1E = true)
    (hInv5 : v2HeapInv H5 (bagAdd (v2BagOfOptPtr t1) (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R))))))
    (hm5 : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H5, ext) stRaw rt pool envRaw ⋆ ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout) m5)
    (hQ : ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' →
      (∀ q c, ext q = some c → q ≠ td.c3.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed →
      sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngIdx = td.ngIdx →
      fb2WhnfTdPres eE H H' td td' →
      v2ObsTcWhnfOk H' ed td' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel err pad 0#64 0#64 0#64 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel err pad 0#64 0#64 0#64 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((ok = true ∧ r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) ∨
       (ok = false ∧ r = 0#64 ∧ err ≠ 0#32)) →
      Q (ok, r, err, ()) m') :
    cCall1 (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k2)
      "lk_expr_map_insert" t5 i32 (rt, pool, stRaw + 112#64, e, t1, ())
      (fun ins m8 =>
        if ins = 2#32 then
          mTcFailOom (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
            lkSfAccHookMod.fns) k2) tc (fun ec =>
            cDec (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
              lkSfAccHookMod.fns) k2) rt t1 (cDec (semAt (foldFnEnv ro sfBotCodeSpec
                (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k2) rt e
                (fun m' => Q (false, 0#64, ec, ()) m'))) m8
        else cDec (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
            lkSfAccHookMod.fns) k2) rt e (fun m' => Q (true, t1, 0#32, ()) m') m8) m5 := by
  let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)
  let Rrest5 := bagAdd (v2BagOfOptPtr t1) (bagAdd (v2BagOfOptPtr e)
    (bagAdd (bagSingle td.ngPfx) (bagAdd td.c0.bag (bagAdd td.c1.bag
      (bagAdd td.c2.bag (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag Rbase))))))))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hDec2 := v2Obs_fb_lift_ext api ro hk2 hmb2 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hSetErr2 := v2Obs_fb_lift_ext api ro hk2 hmb2 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hMapIns := v2Obs_fb_lift_ext api ro hk2 hmb2 (by decide) (by decide) (by decide)
    (v2Obs_fb_lift_mpz_extra 33 rfl)
  have hBagC3Swap : bagAdd (v2BagOfOptPtr t1) (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R)))) =
      bagAdd td.c3.bag Rrest5 := by
    funext q; simp only [Rrest5, Rbase, LkDecodeTcStateData.bag, bagAdd]; omega
  have heR5 : HeapReach H5 (rcSupp Rrest5) e := TwoZoneReach.root (by
    simp only [Rrest5, rcSupp, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte, bagSingle]; omega)
  have ht1R5 : HeapReach H5 (rcSupp Rrest5) t1 := TwoZoneReach.root (by
    simp only [Rrest5, rcSupp, bagAdd, v2BagOfOptPtr, ht1Ne, ↓reduceIte, bagSingle]; omega)
  let Fc3 : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    td.c0.mem (H5, ext) (stRaw + 40#64) ⋆ td.c1.mem (H5, ext) (stRaw + 64#64) ⋆
    td.c2.mem (H5, ext) (stRaw + 88#64) ⋆ td.c4.mem (H5, ext) (stRaw + 136#64) ⋆
    td.s0.mem (H5, ext) (stRaw + 160#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆
    sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
    ed.mem (H5, ext) envRaw ⋆ Freg ⋆ Fout
  have hSplC3 : ∀ q c, ext q = some c → (td.c3.es ≠ 0#64 ∧ q = td.c3.es) ∨
      (∀ mF, Fc3 mF → q ∈ mF) := by
    intro q c hq
    by_cases hqc3 : td.c3.es ≠ 0#64 ∧ q = td.c3.es
    · exact Or.inl hqc3
    · right; intro mF hmF
      rcases hSplit q c hq with ⟨_, hqTc⟩ | hqSt | hqEnv | ⟨hneE, hqEs⟩ | hBuf | hF'
      · rw [hqTc]; exact sep_mem_of_left (by
          unfold Fc3 sfTcMem at hmF; fperm hmF) fun _ => v2Obs_fb2_cell64_mem_base
      · rw [hqSt]; exact sep_mem_of_left (by
          unfold Fc3 at hmF; fperm hmF) fun _ => v2Obs_fb2_cell64_mem_base
      · rw [hqEnv]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc3 at hmF; fperm hmF :
          (ed.mem (H5, ext) envRaw ⋆ _) mF)
        rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (v2Obs_fb2_env_base_in_mem hEnv5 hmE)
      · rw [hqEs]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc3 at hmF; fperm hmF :
          (ed.mem (H5, ext) envRaw ⋆ _) mF)
        rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv5 hneE hmE)
      · have step : ∀ (a : AllocMap) (es : BitVec 64) (tok : Option Nat),
            (if es = 0#64 then a else
              match tok with | some k => AllocMap.insert a es k | none => a) q = some c →
            (es ≠ 0#64 ∧ q = es) ∨ a q = some c := fun _ _ _ h =>
          (v2Obs_fb2_cacheBuf_ins.mp h).imp (fun x => ⟨x.1, x.2.1⟩) And.right
        have hInM : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
            sfSafeExprMapInv (H5, ext) d → (d.mem (H5, ext) mp ⋆ Rx) mF → d.es ≠ 0#64 →
            q = d.es → q ∈ mF := fun hMd hM hne heq => by
          subst heq; obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp hM
          rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_map_es_in_mem hMd hne hmD)
        have hInP : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
            sfSafeExprPsetInv (H5, ext) d → (d.mem (H5, ext) mp ⋆ Rx) mF → d.es ≠ 0#64 →
            q = d.es → q ∈ mF := fun hPd hM hne heq => by
          subst heq; obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp hM
          rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_pset_es_in_mem hPd hne hmD)
        unfold v2TcCacheBufs at hBuf
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInP hTc5.2.2.2.2.2.2.2.2.2 (by
          unfold Fc3 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInP hTc5.2.2.2.2.2.2.2.2.1 (by
          unfold Fc3 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc5.2.2.2.2.2.2.2.1 (by
          unfold Fc3 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with h | hBuf; exact absurd h hqc3
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc5.2.2.2.2.2.1 (by
          unfold Fc3 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc5.2.2.2.2.1 (by
          unfold Fc3 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc5.2.2.2.1 (by
          unfold Fc3 at hmF; fperm hmF) hn heq
        simp [AllocMap.empty] at hBuf
      · obtain ⟨mF0, _, huF, _, hmF0, _⟩ := sep_iff.mp (by
          unfold Fc3 at hmF; fperm hmF : (Fout ⋆ _) mF)
        rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hF' mF0 hmF0)
  refine ⟨fun r m8 => ∃ H8 ext8 c3',
      LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd c3'.bag Rrest5))) H5 H8 ∧
      (∀ q c, ext q = some c → q ≠ td.c3.es → ext8 q = some c) ∧
      (∀ q c, ext8 q = some c →
        (c3'.es ≠ 0#64 ∧ q = c3'.es ∧ c3'.tokEs = some c) ∨
        ((td.c3.es ≠ 0#64 → q ≠ td.c3.es) ∧ ext q = some c)) ∧
      sfSafeExprMapInv (H8, ext8) c3' ∧
      v2HeapInv H8 (bagAdd c3'.bag Rrest5) ∧
      (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆ c3'.mem (H8, ext8) (stRaw + 112#64) ⋆
        Fc3) m8 ∧
      (∀ s ∈ c3'.slots, s.st = 1#32 →
        (∃ s0 ∈ td.c3.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) ∨
        (s.val = t1 ∧ ∃ kE', LiveExprIn H8 s.key kE' ∧ kE'.eqv eE = true)),
    hMapIns (rt, pool, stRaw + 112#64, e, t1, ()) m5 _ _
      (v2Obs_fb_mapInsert_v2 (hBagC3Swap ▸ hInv5) hTc5.2.2.2.2.2.2.1 hSplC3 he5 ht1L heR5 ht1R5
        (by unfold LkDecodeTcStateData.mem at hm5; dsimp only [Fc3]; fperm hm5)
        fun _ H8 ext8 c3' m8 hle8 hKeep8 hExtNew8 _ hMap8 hInv8 hm8 hProv8 =>
          ⟨H8, ext8, c3', hle8, hKeep8, hExtNew8, hMap8, hInv8, hm8, hProv8⟩), ?_⟩
  rintro ⟨ins, ⟨⟩⟩ m8 ⟨H8, ext8, c3', hle58, hKeep8, hExtNew8, hMap8, hInv8, hm8, hProv8⟩
  let td8 : LkDecodeTcStateData := { td with c3 := c3' }
  have hle58R : LkHeapLeOn (HeapReach H5 (rcSupp Rrest5)) H5 H8 :=
    hle58.anti fun q hq => heapReach_mono_roots (fun x hx => by
      unfold rcSupp at hx ⊢; unfold bagAdd; omega) hq
  have hle08 : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H8 :=
    lkHeapLeOn_reach_trans
      (hle05.anti fun q hq => heapReach_mono_roots (fun x hx => by
        simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
      (hle58R.anti fun q hq => heapReach_mono_roots (fun x hx => by
        simp only [Rrest5, Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
  have hKeepNonC3 : ∀ q c, ext q = some c → (∀ mF, Fc3 mF → q ∈ mF) → ext8 q = some c :=
    fun q c hq hInF => by
      by_cases hqc3 : q = td.c3.es
      · subst hqc3
        by_cases h0 : td.c3.es = 0#64
        · exact absurd h0 (fb2_ext_some_ne0 (by fperm hm5) hq)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm5; dsimp only [Fc3]
            fperm hm5 : (td.c3.mem (H5, ext) (stRaw + 112#64) ⋆
              (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆ Fc3)) m5)
          obtain ⟨_, mF, huR, _, _, hmF⟩ := sep_iff.mp hmRest
          have hInC : td.c3.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc5.2.2.2.2.2.2.1 h0 hmC
          have hInR : td.c3.es ∈ mRest := by
            rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hInF mF hmF)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
      · exact hKeep8 q c hq hqc3
  have hEnv8 : sfSafeEnvInv (H8, ext8) envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun p => ed.es ≠ 0#64 ∧ p = ed.es) hEnv5
      (lkDecodePreservesOn_of_heapLeOn
        (hle58R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          simp only [Rrest5, Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC3 p c hp fun mF hmF => by
          subst heq; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc3 at hmF; fperm hmF :
            (ed.mem (H5, ext) envRaw ⋆ _) mF)
          rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv5 hne hmE))) hInv8.1.1
  have hMemL : ∀ {A B : Mem 64 → Prop} {q mx}, (A ⋆ B) mx → (∀ mA, A mA → q ∈ mA) → q ∈ mx :=
    fun h hA => let ⟨_, _, hu, _, hmA, _⟩ := sep_iff.mp h
      by rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hA _ hmA)
  have hMemR : ∀ {A B : Mem 64 → Prop} {q mx}, (A ⋆ B) mx → (∀ mB, B mB → q ∈ mB) → q ∈ mx :=
    fun h hB => let ⟨_, _, hu, _, _, hmB⟩ := sep_iff.mp h
      by rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hB _ hmB)
  have hMapPres : ∀ {d : LkDecodeExprMapData},
      sfSafeExprMapInv (H5, ext) d → (∀ q, d.bag q ≤ Rrest5 q) →
      (∀ mF, Fc3 mF → d.es ≠ 0#64 → d.es ∈ mF) → sfSafeExprMapInv (H8, ext8) d :=
    fun {d} hMd hB hIn => sfSafeExprMapInv_preserve (KeepRaw := fun p => d.es ≠ 0#64 ∧ p = d.es) hMd
      (lkDecodePreservesOn_of_heapLeOn
        (hle58R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          have := hB x; unfold rcSupp at hx ⊢; omega) hq)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC3 p c hp fun mF hmF => heq ▸ hIn mF hmF hne))
  have hPsetPres : ∀ {d : LkDecodeExprPsetData},
      sfSafeExprPsetInv (H5, ext) d → (∀ q, d.bag q ≤ Rrest5 q) →
      (∀ mF, Fc3 mF → d.es ≠ 0#64 → d.es ∈ mF) → sfSafeExprPsetInv (H8, ext8) d :=
    fun {d} hPd hB hIn => sfSafeExprPsetInv_preserve (KeepRaw := fun p => d.es ≠ 0#64 ∧
      p = d.es) hPd
      (lkDecodePreservesOn_of_heapLeOn
        (hle58R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          have := hB x; unfold rcSupp at hx ⊢; omega) hq)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC3 p c hp fun mF hmF => heq ▸ hIn mF hmF hne))
  have hInC0 : ∀ mF, Fc3 mF → td.c0.es ≠ 0#64 → td.c0.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemL h fun _ h => hMemL h fun _ h => hMemR h fun _ hmD =>
          v2Obs_fb2_map_es_in_mem hTc5.2.2.2.1 hne hmD
  have hInC1 : ∀ mF, Fc3 mF → td.c1.es ≠ 0#64 → td.c1.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemL h fun _ h => hMemR h fun _ hmD => v2Obs_fb2_map_es_in_mem hTc5.2.2.2.2.1 hne hmD
  have hInC2 : ∀ mF, Fc3 mF → td.c2.es ≠ 0#64 → td.c2.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_map_es_in_mem hTc5.2.2.2.2.2.1 hne hmD
  have hInC4 : ∀ mF, Fc3 mF → td.c4.es ≠ 0#64 → td.c4.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_map_es_in_mem hTc5.2.2.2.2.2.2.2.1 hne hmD
  have hInS0 : ∀ mF, Fc3 mF → td.s0.es ≠ 0#64 → td.s0.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_pset_es_in_mem hTc5.2.2.2.2.2.2.2.2.1 hne hmD
  have hInS1 : ∀ mF, Fc3 mF → td.s1.es ≠ 0#64 → td.s1.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_pset_es_in_mem hTc5.2.2.2.2.2.2.2.2.2 hne hmD
  have hTc8 : sfSafeTcInv (H8, ext8) stRaw envRaw td8 :=
    ⟨hTc5.1, hTc5.2.1,
     (let ⟨nmV, hnmV⟩ := hTc5.2.2.1
      ⟨nmV, lkDecodeDenNz_mono_on (p := td.ngPfx) hle58R (heapClosed_reach H5 _)
        (TwoZoneReach.root (by
          simp only [Rrest5, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hnmV⟩),
     hMapPres (d := td.c0) hTc5.2.2.2.1 (fun q => by simp only [Rrest5, bagAdd]; omega) hInC0,
     hMapPres (d := td.c1) hTc5.2.2.2.2.1 (fun q => by simp only [Rrest5, bagAdd]; omega) hInC1,
     hMapPres (d := td.c2) hTc5.2.2.2.2.2.1 (fun q => by simp only [Rrest5, bagAdd]; omega) hInC2,
     hMap8,
     hMapPres (d := td.c4) hTc5.2.2.2.2.2.2.2.1 (fun q => by
       simp only [Rrest5, bagAdd]; omega) hInC4,
     hPsetPres (d := td.s0) hTc5.2.2.2.2.2.2.2.2.1 (fun q => by
       simp only [Rrest5, bagAdd]; omega) hInS0,
     hPsetPres (d := td.s1) hTc5.2.2.2.2.2.2.2.2.2 (fun q => by
       simp only [Rrest5, bagAdd]; omega) hInS1⟩
  have hDisjC3 : c3'.es ≠ 0#64 →
      (td.c0.es ≠ 0#64 → c3'.es ≠ td.c0.es) ∧ (td.c1.es ≠ 0#64 → c3'.es ≠ td.c1.es) ∧
      (td.c2.es ≠ 0#64 → c3'.es ≠ td.c2.es) ∧ (td.c4.es ≠ 0#64 → c3'.es ≠ td.c4.es) ∧
      (td.s0.es ≠ 0#64 → c3'.es ≠ td.s0.es) ∧ (td.s1.es ≠ 0#64 → c3'.es ≠ td.s1.es) := by
    intro hne3
    obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by fperm hm8 :
      (c3'.mem (H8, ext8) (stRaw + 112#64) ⋆ (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
        Fc3)) m8)
    have hInC : c3'.es ∈ mC := v2Obs_fb2_map_es_in_mem hMap8 hne3 hmC
    obtain ⟨_, mF, huR, _, _, hmF⟩ := sep_iff.mp hmRest
    have hNe : ∀ {es : BitVec 64}, (∀ mX, Fc3 mX → es ≠ 0#64 → es ∈ mX) → es ≠ 0#64 →
        c3'.es ≠ es := fun hIn hne heq => by
      have hInR : c3'.es ∈ mRest := by
        rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
        rw [heq]; exact hIn mF hmF hne
      exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
        (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
    exact ⟨hNe hInC0, hNe hInC1, hNe hInC2, hNe hInC4, hNe hInS0, hNe hInS1⟩
  have hSplit8 : v2ExtFramedSplit ext8 tc stRaw envRaw ed td8 Fout := fun q c hq => by
    rcases hExtNew8 q c hq with hc3 | ⟨hne3, hq0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (v2Obs_fb2_cacheBuf_upd_c3 hDisjC3 (Or.inl
        hc3))))))
    · rcases hSplit q c hq0 with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (v2Obs_fb2_cacheBuf_upd_c3 hDisjC3 (Or.inr
          ⟨hne3, h5⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  have hCok8 : v2ObsTcWhnfOk H8 ed td8 := by
    have hBackInert : ∀ {eX : LkExpr}, v2ObsWhnfCacheInert H8 ed eX →
        v2ObsWhnfCacheInert H5 ed eX := fun {eX} hIn8 => by
      have h1 := fb2_whnfInert_back (Rrest := bagEmpty)
        (hle58R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          simp only [Rrest5, Rbase, bagEmpty, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (v2Obs_whnfCacheInert_to_inert hIn8)
      cases eX <;> first | exact h1 | exact hIn8.elim
    have hCok5_noC3 : v2ObsTcWhnfOk H8 ed { td with c3 := LkDecodeExprMapData.empty } :=
      v2Obs_tcWhnfOk_mono (envRaw := envRaw) (stRaw := stRaw)
        (R := bagAdd (v2BagOfOptPtr t1) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R)))
        ⟨hTc5.1, hTc5.2.1, hTc5.2.2.1, hTc5.2.2.2.1, hTc5.2.2.2.2.1, hTc5.2.2.2.2.2.1,
         ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩,
         hTc5.2.2.2.2.2.2.2.1, hTc5.2.2.2.2.2.2.2.2.1, hTc5.2.2.2.2.2.2.2.2.2⟩
        hInv8.1.1 (hle58R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          simp only [Rrest5, Rbase, LkDecodeTcStateData.bag, LkDecodeExprMapData.bag,
            LkDecodeExprMapData.empty, bagOfExprMapSlots, bagEmpty, rcSupp,
              bagAdd] at hx ⊢; omega) hq)
        ⟨hCok5.1, (fun _ hs => nomatch hs)⟩
    refine ⟨hCok5_noC3.1, fun s hs hst kE hk8 hIn8 => ?_⟩
    rcases hProv8 s hs hst with ⟨s0, hs0, hst0, hkEq, hvEq⟩ | ⟨hvEq, kE', hk8', hEqv'⟩
    · have hne5 : td.c3.es ≠ 0#64 := fun h0 => by
        rw [(hTc5.2.2.2.2.2.2.1.1 h0).2.2.1] at hs0; cases hs0
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hTc5.2.2.2.2.2.2.1.2 hne5).2.2.2.2.2.2.2.2.2.2 s0 hs0 hst0
      have ⟨hbk, hbv⟩ := v2Obs_fb2_bagOfMapSlots_pos hs hst
      dsimp only [td8] at hbk hbv
      have hRk : HeapReach H5 (rcSupp (bagAdd c3'.bag Rrest5)) s0.key :=
        TwoZoneReach.root (by rw [hkEq]; unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)
      have hRv : HeapReach H5 (rcSupp (bagAdd c3'.bag Rrest5)) s0.val :=
        TwoZoneReach.root (by rw [hvEq]; unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)
      have hkEqE := liveExprIn_func hInv8.1.1
        (liveExprIn_mono_on hle58 (heapClosed_reach H5 _) hRk hk0) (hkEq ▸ hk8)
      subst hkEqE
      obtain ⟨vE, hv5, hEqv⟩ := hCok5.2 s0 hs0 hst0 k0 hk0 (hBackInert hIn8)
      exact ⟨vE, hvEq ▸ liveExprIn_mono_on hle58 (heapClosed_reach H5 _) hRv hv5, hEqv⟩
    · subst hvEq
      have hEqK := liveExprIn_func hInv8.1.1 hk8 hk8'; subst hEqK
      exact ⟨t1E, liveExprIn_mono_on hle58R (heapClosed_reach H5 _) ht1R5 ht1L,
        v2Obs_eqv_trans hEqv' ht1Eqv⟩
  have hTdPresLift : ∀ {H9 : LkHeapMap} {R9 : Bag},
      LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd td8.bag R9))) H8 H9 →
        fb2WhnfTdPres eE H H9 td td8 :=
    fun {_ _} hle89 => fb2_tdPres_of_c3_insert (Rrest5 := Rrest5) hle05 hle58
      (fun q => by
        simp only [Rrest5, LkDecodeTcStateData.bag, LkDecodeExprMapData.bag,
          LkDecodeExprMapData.empty, bagOfExprMapSlots, bagEmpty, bagAdd]; omega)
      ht1L ht1Eqv ht1R5 hProv8 hle89
  have hm8Full := fb2_c3_mem_rebuild hEnv5 hKeepNonC3 hInC0 hInC1 hInC2 hInC4 hInS0 hInS1 hm8
  have hFr8 : ∀ {erX : BitVec 32}, LkExtFramed ext8
      (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel erX pad 0#64 0#64 0#64 0#64 nms ⋆
       td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) :=
    fun {erX} => fb2_extFramed_of_split_tc hEnv8 hSplit8
  have hInv0 : bagAdd (v2BagOfOptPtr 0#64) (bagAdd td8.bag Rbase) = bagAdd td8.bag Rbase := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hBag8 : bagAdd c3'.bag Rrest5 = rcAdd1 (bagAdd (v2BagOfOptPtr t1) (bagAdd td8.bag Rbase))
    e := by
    funext q; simp only [Rrest5, Rbase, td8, LkDecodeTcStateData.bag, rcAdd1, bagAdd, v2BagOfOptPtr,
      he0, ↓reduceIte, bagSingle]; split <;> omega
  by_cases hins2 : ins = 2#32
  · rw [ite_eq_left hins2]
    refine ⟨fun () m9 =>
        (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
          sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) m9,
      hSetErr2 (tc, 15#32, 0#64, 0#64, 0#64, ()) m8 _ _ (v2Obs_fb2_setErr_zero (by fperm hm8Full)
        fun m9 hm9 => by fperm hm9), ?_⟩
    rintro ⟨⟩ m9 hm9
    refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm9; fperm hm9, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    have hBag8t : bagAdd c3'.bag Rrest5 = rcAdd1 (rcAdd1 (bagAdd td8.bag Rbase) e) t1 := by
      funext q; simp only [Rrest5, Rbase, td8, LkDecodeTcStateData.bag, rcAdd1, bagAdd,
        v2BagOfOptPtr,
        he0, ht1Ne, ↓reduceIte, bagSingle]; split <;> split <;> omega
    refine ⟨fun _ m10 => ∃ H10,
        LkHeapLeOn (HeapReach H8 (rcSupp (rcAdd1 (bagAdd td8.bag Rbase) e))) H8 H10 ∧
        v2HeapInv H10 (rcAdd1 (bagAdd td8.bag Rbase) e) ∧
        (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
          sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) m10,
      hDec2 (rt, t1, ()) m9 _ _ (v2HeapInv_dec hFr8 (hBag8t ▸ hInv8) (by fperm hm9)
        fun _ H10 m10 hle10 _ hInv10 hm10 => ⟨H10, hle10, hInv10, by fperm hm10⟩), ?_⟩
    rintro _ m10 ⟨H10, hle810, hInv10, hm10⟩
    refine ⟨fun _ m11 => Q (false, 0#64, 15#32, ()) m11,
      hDec2 (rt, e, ()) m10 _ _ (v2HeapInv_dec hFr8 hInv10 (by fperm hm10)
        fun _ H11 m11 hle1011 _ hInv11 hm11 => by
          have hle811 : LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd td8.bag Rbase))) H8 H11 :=
            lkHeapLeOn_reach_trans
              (hle810.anti fun q hq => heapReach_mono_roots
                (fun x hx => by unfold rcSupp at hx ⊢; unfold rcAdd1; split <;> omega) hq) hle1011
          have hle011 := lkHeapLeOn_reach_trans hle08 (hle811.anti fun q hq =>
            heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          have hEnv11 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv8
            (lkDecodePreservesOn_of_heapLeOn (hle811.anti fun q hq =>
              heapReach_mono_roots (fun x hx => by
                simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
              (fun _ _ _ hp => hp)) hInv11.1.1
          have hTc11 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc8
            (lkDecodePreservesOn_of_heapLeOn (hle811.anti fun q hq =>
              heapReach_mono_roots (fun x hx => by
                simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
              (fun _ _ _ hp => hp))
          have hCok11 := v2Obs_tcWhnfOk_mono hTc8 hInv11.1.1
            (hle811.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) hCok8
          exact hQ false 0#64 15#32 H11 ext8 td8 m11 hle011 hKeep8 hSplit8 hEnv11 hTc11 rfl
            (hTdPresLift hle811) hCok11
            (hInv0.symm ▸ hInv11)
            (fun q c hq mx hmx => hFr8 q c hq mx (by
              have h1 := fb2_tc_env_mem_swap (HA := H11) (HB := H8) (by fperm hmx); fperm h1))
            (by have h1 := fb2_tc_env_mem_swap (HA := H8) (HB := H11) (by fperm hm11); fperm h1)
            (Or.inr ⟨rfl, rfl, by decide⟩)),
      fun _ _ h => h⟩
  · rw [ite_eq_right hins2]
    refine ⟨fun _ m9 => Q (true, t1, 0#32, ()) m9,
      hDec2 (rt, e, ()) m8 _ _ (v2HeapInv_dec hFr8 (hBag8 ▸ hInv8) (by fperm hm8Full)
        fun _ H9 m9 hle89 _ hInv9 hm9 => by
          have hle09 := lkHeapLeOn_reach_trans hle08 (hle89.anti fun q hq =>
            heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          have hEnv9 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv8
            (lkDecodePreservesOn_of_heapLeOn (hle89.anti fun q hq =>
              heapReach_mono_roots (fun x hx => by
                simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
              (fun _ _ _ hp => hp)) hInv9.1.1
          have hTc9 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc8
            (lkDecodePreservesOn_of_heapLeOn (hle89.anti fun q hq =>
              heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
              (fun _ _ _ hp => hp))
          have hCok9 := v2Obs_tcWhnfOk_mono (R := bagAdd (v2BagOfOptPtr t1)
              (bagAdd (v2BagOfOptPtr lh) R)) hTc8 hInv9.1.1
            (hle89.anti fun q hq => heapReach_mono_roots
              (fun x hx => by simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq) hCok8
          have ht1L9 : LiveExprIn H9 t1 t1E := liveExprIn_mono_on hle89 (heapClosed_reach H8 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ht1Ne, ↓reduceIte, bagSingle]; omega))
            (liveExprIn_mono_on hle58R (heapClosed_reach H5 _) ht1R5 ht1L)
          exact hQ true t1 0#32 H9 ext8 td8 m9 hle09 hKeep8 hSplit8 hEnv9 hTc9 rfl
            (hTdPresLift (R9 := bagAdd (v2BagOfOptPtr t1) Rbase)
              (hle89.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega)) hCok9 hInv9
            (fun q c hq mx hmx => hFr8 q c hq mx (by
              have h1 := fb2_tc_env_mem_swap (HA := H9) (HB := H8) (by fperm hmx); fperm h1))
            (by have h1 := fb2_tc_env_mem_swap (HA := H8) (HB := H9) (by fperm hm9); fperm h1)
            (Or.inl ⟨rfl, ht1Ne, rfl, t1E, ht1L9, ht1Eqv⟩)),
      fun _ _ h => h⟩

private theorem fb2_whnf_retDirect {Γ : Env}
    {rt pool envRaw stRaw tc e lh ln lp lps fuel nms : BitVec 64} {ds er pad : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {R : Bag} {eE : LkExpr} {F Fout : Mem 64 → Prop} {m : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hCok : v2ObsTcWhnfOk H ed td)
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hFr : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F))
    (he : LiveExprIn H e eE)
    (heRall : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R)))) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m) :
    cInc Γ e (fun m' =>
      ∃ fuel' H' ext' td',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' ∧
        (∀ q c, ext q = some c → q ≠ td.c3.es → ext' q = some c) ∧
        v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout ∧
        sfSafeEnvInv (H', ext') envRaw ed ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
        td'.ngIdx = td.ngIdx ∧
        fb2WhnfTdPres eE H H' td td' ∧
        v2ObsTcWhnfOk H' ed td' ∧
        v2HeapInv H' (bagAdd (v2BagOfOptPtr e) (bagAdd td'.bag
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) ∧
        LkExtFramed ext'
          (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
           td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
          sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F) m' ∧
        ((true = true ∧ e ≠ 0#64 ∧ (0#32 : BitVec 32) = 0#32 ∧
          ∃ rE, LiveExprIn H' e rE ∧ eE.eqv rE = true) ∨
         (true = false ∧ e = 0#64 ∧ (0#32 : BitVec 32) ≠ 0#32))) m := by
  have he0 : e ≠ 0#64 := liveExprIn_ne_zero he
  have hInvInc : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e =
      bagAdd (v2BagOfOptPtr e) (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) := by
    funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte, bagSingle]; split <;> omega
  refine ⟨fun () m' => LkHeapLeOn (fun _ => True) H (H.incAtN e 1) ∧
      v2HeapInv (H.incAtN e 1)
        (rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e) ∧
      (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m',
    hInc (e, ()) m _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH he) (Or.inr (Or.inr heRall))
      (by fperm hm) fun m' hSub' hInv' hm' => ⟨hSub', hInv', by fperm hm'⟩), ?_⟩
  rintro ⟨⟩ m' ⟨hSub', hInv', hm'⟩
  have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hSub'.anti fun _ _ => trivial) (fun _ _ _ hp => hp)) hInv'.1.1
  have hTc' := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hSub'.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
  have hCok' := v2Obs_tcWhnfOk_mono (R := R) hTc hInv'.1.1
    (hSub'.anti fun _ _ => trivial) hCok
  exact ⟨fuel, H.incAtN e 1, ext, td, hSub'.anti fun _ _ => trivial, fun _ _ h _ => h, hSplit,
    hEnv', hTc', rfl, fb2_tdPres_of_same (R := R) (hSub'.anti fun _ _ => trivial), hCok',
    hInvInc ▸ hInv',
    fun q c hq mx hmx => hFr q c hq mx (by
      have h1 := fb2_tc_env_mem_swap (HA := H.incAtN e 1) (HB := H) (by fperm hmx); fperm h1),
    by have h1 := fb2_tc_env_mem_swap (HA := H) (HB := H.incAtN e 1) (by fperm hm'); fperm h1,
    Or.inl ⟨rfl, he0, rfl, eE, liveExprIn_mono_on (hSub'.anti fun _ _ => trivial)
      (heapClosed_reach H _) heRall he, v2Obs_eqv_refl eE⟩⟩

private theorem fb2_lkTcWhnf_whnfOk {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 14 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt pool envRaw stRaw tc e lh ln lp lps fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag} {eE : LkExpr}
    {Freg Fout : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hCok : v2ObsTcWhnfOk H ed td)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (hFr : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout))
    (htc8 : tc + 8#64 ≠ 0#64) (hfuel : 2 ≤ fuel.toNat)
    (he : LiveExprIn H e eE) (hIn : v2ObsWhnfInert H ed eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m)
    (hQ : ∀ (r : BitVec 64) (err : BitVec 32) (fuel' : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' →
      (∀ q c, ext q = some c → q ≠ td.c3.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed →
      sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngIdx = td.ngIdx →
      fb2WhnfTdPres eE H H' td td' →
      v2ObsTcWhnfOk H' ed td' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) ∨
       (r = 0#64 ∧ err ≠ 0#32)) →
      Q (r, ()) m') :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_whnf" t2 [i64] (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)
  let Rall := bagAdd td.bag Rbase
  let F : Mem 64 → Prop := Freg ⋆ Fout
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  let k1 := k - stepCost; let k2 := k1 - stepCost
  have hk2 : minFloor + 12 * stepCost ≤ k2 := by omega
  have hmb2 : k2 ≤ maxB := by omega
  have hTag := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hInc := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hDec1 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k1) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hDec2 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hIsLet := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (v2Obs_fb_lift_lower_extra 29 rfl)
  have hSync := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv)
  have hSetErr2 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hMapFind := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (v2Obs_fb_lift_mpz_extra 32 rfl)
  have heRall : HeapReach H (rcSupp Rall) e :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR
  have hInv0 : ∀ {td' : LkDecodeTcStateData},
      bagAdd (v2BagOfOptPtr 0#64) (bagAdd td'.bag Rbase) = bagAdd td'.bag Rbase := fun {_} => by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hInvInc : ∀ {p : BitVec 64} {td' : LkDecodeTcStateData}, p ≠ 0#64 →
      rcAdd1 (bagAdd td'.bag Rbase) p = bagAdd (v2BagOfOptPtr p) (bagAdd td'.bag Rbase) :=
    fun {p} _ hp => by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hp, ↓reduceIte,
        bagSingle]; split <;> omega
  let Ppost : Post tExpE := fun (ok, r, err, ()) m' =>
    ∃ fuel' H' ext' td',
      LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' ∧
      (∀ q c, ext q = some c → q ≠ td.c3.es → ext' q = some c) ∧
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout ∧
      sfSafeEnvInv (H', ext') envRaw ed ∧
      sfSafeTcInv (H', ext') stRaw envRaw td' ∧
      td'.ngIdx = td.ngIdx ∧
      fb2WhnfTdPres eE H H' td td' ∧
      v2ObsTcWhnfOk H' ed td' ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag Rbase)) ∧
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F) m' ∧
      ((ok = true ∧ r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) ∨
       (ok = false ∧ r = 0#64 ∧ err ≠ 0#32))
  refine api.step (k := k) hMemLk (by omega) (by omega) hmb ?_
  refine lk_tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Q _ ?_
  refine ⟨stRaw, _, by unfold sfTcMem at hm; fperm hm, rt, _,
    by unfold LkDecodeTcStateData.mem at hm; fperm hm, Ppost, ?_, ?_⟩
  · refine api.step (k := k1) hMemLean (by omega) (by omega) (by omega) ?_
    refine lean__tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Ppost _ ?_
    refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm; fperm hm, ?_⟩
    dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
    have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
    have hInvSwap0 : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd ed.bag R)) := by
      funext q; simp only [bagAdd]; omega
    have hRetDirect : cInc (semAt Γ1b k2) e (fun m' => Ppost (true, e, 0#32, ()) m') m :=
      fb2_whnf_retDirect hInc hEnv hTc hCok hSplit hInv
        (fun q c hq mx hmx => hFr q c hq mx (by unfold F at hmx; fperm hmx))
        he heRall (by unfold F; fperm hm)
    refine ⟨fun r m1 => r.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m = m1,
      hTag (e, ()) m _ _ (liveExprIn_lkObjTagSpec hLh0 he ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨tg, ⟨⟩⟩ m1 ⟨htg, rfl⟩
    have htg' : tg = BitVec.ofNat 32 (lkExprTag eE) := htg
    subst htg'
    cases eE with
    | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ =>
      rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]; exact hRetDirect
    | fvar fid =>
      rw [ite_eq_right (by dsimp only [lkExprTag]; decide),
          ite_eq_right (by dsimp only [lkExprTag]; decide),
          ite_eq_left (show (BitVec.ofNat 32 (lkExprTag (LkExpr.fvar fid)),
            (PUnit.unit : PUnit.{1})).fst = 1#32 from rfl)]
      refine ⟨fun r m2 => r.1 = 0#32 ∧ m = m2,
        hIsLet (tc + 8#64, e, ()) m _ _ (v2Obs_fb2_lctxAllCdecl_isLet0 htc8 hLh0
          (hInvSwap0 ▸ hInv) hLctx hAllCd ⟨_, by unfold sfTcMem at hm; fperm hm⟩
          he (hInvSwap0 ▸ heRall) ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨il, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; rw [ite_eq_left rfl]; exact hRetDirect
    | const _ _ | lam _ _ _ _ | app _ _ =>
      rw [ite_eq_right (by dsimp only [lkExprTag]; decide),
          ite_eq_right (by dsimp only [lkExprTag]; decide),
          ite_eq_right (by dsimp only [lkExprTag]; decide)]
      dsimp only [leanTcWhnfAfterFvar]
      refine ⟨fun () m2 => m = m2,
        hSync (tc, ()) m _ _ (v2Obs_fb2_syncEnv_noop hEnv hVer (by fperm hm) rfl), ?_⟩
      rintro ⟨⟩ m2 rfl
      refine ⟨stRaw, _, by unfold sfTcMem at hm; fperm hm, pool, _,
        by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
      have hBagC3 : ∀ p, td.c3.bag p ≤ Rall p := fun p => by
        dsimp only [Rall, LkDecodeTcStateData.bag]; unfold bagAdd; omega
      refine ⟨fun r m3 => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m3 ∧
          (r.1 = 0#64 ∨ r.1 = 2#64 ∨ ∃ s ∈ td.c3.slots, s.st = 1#32 ∧ s.val = r.1 ∧
            ∃ kE, LiveExprIn H s.key kE ∧ kE.eqv _ = true),
        hMapFind (rt, pool, stRaw + 112#64, e, ()) m _ _ (v2Obs_fb_mapFind_v2 hInv hTc.2.2.2.2.2.2.1
          hBagC3 he heRall (by unfold LkDecodeTcStateData.mem at hm; fperm hm)
          fun hit m3 hm3 hhit => ⟨by unfold LkDecodeTcStateData.mem; fperm hm3, hhit⟩), ?_⟩
      rintro ⟨hit, ⟨⟩⟩ m3 ⟨hm3, hhit⟩
      rcases hhit with rfl | rfl | ⟨s, hs, hst, rfl, kE, hkL, hkEqv⟩
      · rw [ite_eq_right (by decide), ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl)]
        refine ⟨0#64, _, by unfold sfTcMem at hm3; fperm hm3, ?_⟩
        dsimp only; rw [ite_eq_right (fun h => h.1 rfl)]
        have he0 : e ≠ 0#64 := liveExprIn_ne_zero he
        refine ⟨fun () m4 => LkHeapLeOn (fun _ => True) H (H.incAtN e 1) ∧
            v2HeapInv (H.incAtN e 1) (rcAdd1 Rall e) ∧
            (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
              td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m4,
          hInc (e,
            ()) m3 _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH he) (Or.inr (Or.inr heRall))
            (by fperm hm3) fun m4 hSub4 hInv4 hm4 => ⟨hSub4, hInv4, by fperm hm4⟩), ?_⟩
        rintro ⟨⟩ m4 ⟨hSub4, hInv4, hm4⟩
        refine ⟨1, ?_⟩; dsimp only [leanTcWhnfLoop]
        have hEnv4 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
          (lkDecodePreservesOn_of_heapLeOn (hSub4.anti fun _ _ => trivial) (fun _ _ _ hp =>
            hp)) hInv4.1.1
        have hTc4 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
          (lkDecodePreservesOn_of_heapLeOn (hSub4.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
        have hLctx4 : LiveLctxChainMemSafe (H.incAtN e 1) lctxN lh := by
          cases hLctx with
          | nil => exact .nil
          | cons h1 hc he' hr' =>
            exact liveLctxChainMemSafe_mono_on (S := fun _ => True) hSub4
              (fun _ _ _ _ => trivial) trivial (.cons h1 hc he' hr')
        have hAllCd4 := v2Obs_lctxAllCdecl_mono (S := fun _ => True)
          (hSub4.anti fun _ _ => trivial) hLctx (fun _ => TwoZoneReach.root trivial) hAllCd
        have hCok4 := v2Obs_tcWhnfOk_mono (R := R) hTc hInv4.1.1
          (hSub4.anti fun _ _ => trivial) hCok
        have hIn4 := v2Obs_whnfInert_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R))
          hEnv hInv4.1.1 (hSub4.anti fun _ _ => trivial) hIn
        have hBag4 : rcAdd1 Rall e = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr e) R))) := by
          funext q; simp only [Rall, Rbase, rcAdd1, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte,
            bagSingle]
          split <;> omega
        have hm4' : (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
            td.mem (H.incAtN e 1, ext) stRaw rt pool envRaw ⋆ ed.mem (H.incAtN e 1, ext) envRaw ⋆
              F) m4 := by
          have h1 := fb2_tc_env_mem_swap (HA := H) (HB := H.incAtN e 1) (by fperm hm4); fperm h1
        have hFr4 : LkExtFramed ext
            (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
             td.mem (H.incAtN e 1, ext) stRaw rt pool envRaw ⋆ ed.mem (H.incAtN e 1, ext) envRaw ⋆
               F) :=
          fun q c hq mx hmx => hFr q c hq mx (by
            have h1 := fb2_tc_env_mem_swap (HA := H.incAtN e 1) (HB := H) (by fperm hmx); fperm h1)
        have heR4 : HeapReach (H.incAtN e 1) (rcSupp (bagAdd td.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R))))) e :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte, bagSingle]; omega)
        refine ⟨fun (ok1, t1, err1, ()) m5 => ∃ fuel5 H5,
            LkHeapLeOn (HeapReach (H.incAtN e 1) (rcSupp (bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R)))))) (H.incAtN e 1) H5 ∧
            v2HeapInv H5 (bagAdd (v2BagOfOptPtr t1) (bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R))))) ∧
            (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel5 err1 pad 0#64 0#64 0#64 0#64 nms
                ⋆
              td.mem (H5, ext) stRaw rt pool envRaw ⋆ ed.mem (H5, ext) envRaw ⋆ F) m5 ∧
            (ok1 = false → t1 = 0#64 ∧ err1 ≠ 0#32) ∧
            (ok1 = true → err1 = 0#32 ∧ t1 ≠ 0#64 ∧ ∃ t1E, LiveExprIn H5 t1 t1E ∧
              LkExpr.eqv _ t1E = true),
          v2Obs_fb2_whnfCore_inert api ro (by omega) hmb2 hEnv4 hTc4 hVer hLctx4 hAllCd4 hCok4
            (hBag4 ▸ hInv4) hFr4 htc8 (by decide) hfuel
            (liveExprIn_mono_on (hSub4.anti fun _ _ => trivial) (heapClosed_reach H _) heRall he)
            hIn4 heR4 hm4'
            (fun ok1 t1 err1 fuel5 H5 m5 hle5 hInv5 hm5 hf5 ht5 =>
              ⟨fuel5, H5, hle5, hInv5, hm5, hf5, ht5⟩), ?_⟩
        rintro ⟨ok1, t1, err1, ⟨⟩⟩ m5 ⟨fuel5, H5, hle5, hInv5, hm5, hf5, ht5⟩
        have hle05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag Rbase))) H H5 :=
          (hSub4.anti fun _ _ => trivial).trans (hle5.anti fun q hq =>
            heapReach_mono_roots (fun x hx => by simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) (hSub4.anti fun _ _ => trivial)
                (fun _ hx => TwoZoneReach.root hx) q hq))
        cases ok1
        · simp only [↓reduceIte]; obtain ⟨rfl, herr1⟩ := hf5 rfl
          have hSwap5 : bagAdd (v2BagOfOptPtr 0#64) (bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R)))) = rcAdd1 Rall e := by
            funext q; simp only [Rall, Rbase, rcAdd1, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte,
              bagSingle, bagEmpty]; split <;> omega
          have hFr5 : LkExtFramed ext
              (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel5 err1 pad 0#64 0#64 0#64 0#64 nms
                ⋆
               td.mem (H5, ext) stRaw rt pool envRaw ⋆ ed.mem (H5, ext) envRaw ⋆ F) :=
                 fun q c hq mx hmx =>
            v2Obs_cell64_dom_eq (tc + 64#64) fuel fuel5
              (F := cell64 tc stRaw ⋆ sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
                cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
                cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 64#64 ⋆
                sfKernelDiagMem (tc + 72#64) err1 pad 0#64 0#64 0#64 ⋆
                cell64 (tc + 104#64) 0#64 ⋆ cell64 (tc + 112#64) nms ⋆
                td.mem (H5, ext) stRaw rt pool envRaw ⋆ ed.mem (H5, ext) envRaw ⋆ F) mx
              (by unfold sfTcMem at hmx; fperm hmx) fun m00 hm00 =>
            v2Obs_fb2_cell32_dom_eq (tc + 72#64) 0#32 err1
              (F := cell64 tc stRaw ⋆ sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
                cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
                cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 64#64 ⋆
                cell64 (tc + 64#64) fuel ⋆ cell (t := i32) (tc + 72#64 + 4#64) pad ⋆
                cell64 (tc + 72#64 + 8#64) 0#64 ⋆ cell64 (tc + 72#64 + 16#64) 0#64 ⋆
                cell64 (tc + 72#64 + 24#64) 0#64 ⋆
                cell64 (tc + 104#64) 0#64 ⋆ cell64 (tc + 112#64) nms ⋆
                td.mem (H5, ext) stRaw rt pool envRaw ⋆ ed.mem (H5, ext) envRaw ⋆ F)
              (by unfold sfKernelDiagMem at hm00; fperm hm00) fun m0 hm0 => hFr q c hq m0 (by
                have h1 := fb2_tc_env_mem_swap (HA := H5) (HB := H) (td := td) (ed := ed)
                  (by fperm hm0)
                unfold sfTcMem sfKernelDiagMem; fperm h1)
          refine ⟨fun _ m6 => Ppost (false, 0#64, err1, ()) m6,
            hDec2 (rt, e, ()) m5 _ _ (v2HeapInv_dec hFr5 (hSwap5 ▸ hInv5) (by fperm hm5)
              fun _ H6 m6 hle56 _ hInv6 hm6 => by
                have hle06 := lkHeapLeOn_reach_trans hle05 hle56
                have hEnv6 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
                  (lkDecodePreservesOn_of_heapLeOn (hle06.anti fun q hq =>
                    heapReach_mono_roots (fun x hx => by
                      simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
                    (fun _ _ _ hp => hp)) hInv6.1.1
                have hTc6 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
                  (lkDecodePreservesOn_of_heapLeOn (hle06.anti fun q hq =>
                    heapReach_mono_roots (fun x hx => by
                      simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
                    (fun _ _ _ hp => hp))
                have hCok6 := v2Obs_tcWhnfOk_mono hTc hInv6.1.1
                  (hle06.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) hCok
                exact ⟨fuel5, H6, ext, td, hle06.anti fun q hq =>
                    heapReach_mono_roots (fun x hx => by
                      simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq,
                  fun _ _ h _ => h, hSplit, hEnv6, hTc6, rfl,
                  fb2_tdPres_of_same hle06, hCok6, hInv0.symm ▸ hInv6,
                  fun q c hq mx hmx => hFr5 q c hq mx (by
                    have h1 := fb2_tc_env_mem_swap (HA := H6) (HB := H5) (by fperm hmx); fperm h1),
                  by have h1 := fb2_tc_env_mem_swap (HA := H5) (HB := H6) (by fperm hm6); fperm h1,
                  Or.inr ⟨rfl, rfl, herr1⟩⟩), fun _ _ h => h⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨rfl, ht1Ne, t1E, ht1L, ht1Eqv⟩ := ht5 rfl
          have hEnv5 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
            (lkDecodePreservesOn_of_heapLeOn (hle05.anti fun q hq =>
              heapReach_mono_roots (fun x hx => by
                simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
              (fun _ _ _ hp => hp)) hInv5.1.1
          have hTc5 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
            (lkDecodePreservesOn_of_heapLeOn (hle05.anti fun q hq =>
              heapReach_mono_roots (fun x hx => by
                simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
              (fun _ _ _ hp => hp))
          have hCok5 := v2Obs_tcWhnfOk_mono hTc hInv5.1.1
            (hle05.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) hCok
          have hIn5 : v2ObsWhnfInert H5 ed t1E :=
            v2Obs_eqv_whnfInert ht1Eqv (v2Obs_whnfInert_mono (R :=
              bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R))
              hEnv hInv5.1.1 (hle05.anti fun q hq => heapReach_mono_roots
                (fun x hx => by simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq) hIn)
          have hLh5 := lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hInv5.1.2.2.2.2.2.1
          refine ⟨fun r m6 => r = (true, false, 0#64, 0#32, ()) ∧ m5 = m6,
            v2Obs_fb2_reduceNat_inert api ro (by omega) hmb2 hLh5 hInv5.1.1 ht1L hIn5 ⟨rfl, rfl⟩,
              ?_⟩
          rintro ⟨okN, hvN, vN, errN, ⟨⟩⟩ m6 ⟨hEqN, rfl⟩
          injection hEqN with h1 h2; injection h2 with h2' _
          subst h1; subst h2'; simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hInv5Swap : bagAdd (v2BagOfOptPtr t1) (bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R)))) =
              bagAdd ed.bag (bagAdd (v2BagOfOptPtr t1) (bagAdd td.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R)))) := by
            funext q; simp only [bagAdd]; omega
          have ht1R5u : HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr t1)
              (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr e) R)))))) t1 :=
            TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ht1Ne, ↓reduceIte, bagSingle]; omega)
          refine ⟨fun r m7 => r.1 = 0#64 ∧ m5 = m7,
            v2Obs_fb2_unfoldDef_inert api ro (by omega) hmb2 hEnv5 (hInv5Swap ▸ hInv5) ht1L hIn5
              ht1R5u
              (by fperm hm5) ⟨rfl, rfl⟩, ?_⟩
          rintro ⟨rawU, ⟨⟩⟩ m7 ⟨rfl, rfl⟩
          dsimp only [mAdoptTcOptRes]
          refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm5; fperm hm5, ?_⟩
          dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl),
            ite_eq_left rfl]
          exact fb2_whnf_c3_insert api ro (by omega) hmb2 hEnv5 hTc5 hCok5 hle05
            hSplit he0 ht1Ne (liveExprIn_mono_on hle05 (heapClosed_reach H _) heRall he) ht1L ht1Eqv
            hInv5 (by unfold F at hm5; fperm hm5)
            fun ok r err H' ext' td' m' h1 h2 h3 h4 h5 h6 hc1 h7 h8 h9 h10 h11 =>
              ⟨fuel5, H', ext', td', h1, h2, h3, h4, h5, h6, hc1, h7, h8,
               fun q c hq mx hmx => h9 q c hq mx (by unfold F at hmx; fperm hmx),
               by unfold F; fperm h10, h11⟩
      · dsimp only; rw [ite_eq_left rfl]
        refine ⟨fun () m4 =>
            (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms
                ⋆
              td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m4,
          hSetErr2 (tc, 15#32, 0#64, 0#64, 0#64, ()) m3 _ _ (v2Obs_fb2_setErr_zero (by fperm hm3)
            fun m4 hm4 => by fperm hm4), ?_⟩
        rintro ⟨⟩ m4 hm4
        refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm4; fperm hm4, ?_⟩
        dsimp only; rw [ite_eq_left (by decide)]
        have hFr4 : LkExtFramed ext
            (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
             td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) :=
          fun q c hq mx hmx => v2Obs_fb2_cell32_dom_eq (tc + 72#64) 0#32 15#32
            (F := cell64 tc stRaw ⋆ sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
              cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
              cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 64#64 ⋆
              cell64 (tc + 64#64) fuel ⋆ cell (t := i32) (tc + 72#64 + 4#64) pad ⋆
              cell64 (tc + 72#64 + 8#64) 0#64 ⋆ cell64 (tc + 72#64 + 16#64) 0#64 ⋆
              cell64 (tc + 72#64 + 24#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆
              cell64 (tc + 112#64) nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F)
            (by unfold sfTcMem sfKernelDiagMem at hmx; fperm hmx) fun m0 hm0 =>
              hFr q c hq m0 (by unfold sfTcMem sfKernelDiagMem; fperm hm0)
        exact ⟨fuel, H, ext, td, LkHeapLeOn.refl _ H, fun _ _ h _ => h, hSplit, hEnv, hTc, rfl,
          fb2_tdPres_of_same (R := R) (LkHeapLeOn.refl _ H), hCok, hInv0.symm ▸ hInv, hFr4, hm4,
          Or.inr ⟨rfl, rfl, by decide⟩⟩
      · have hneC3 : td.c3.es ≠ 0#64 := fun h0 => by
          rw [(hTc.2.2.2.2.2.2.1.1 h0).2.2.1] at hs; cases hs
        obtain ⟨_, ⟨vE0, hv0⟩⟩ := (hTc.2.2.2.2.2.2.1.2 hneC3).2.2.2.2.2.2.2.2.2.2 s hs hst
        have hHitNe0 : s.val ≠ 0#64 := liveExprIn_ne_zero hv0
        have hHitNe2 : s.val ≠ 2#64 := v2Obs_fb2_liveExpr_ne_two hLh0 hv0
        rw [ite_eq_right hHitNe2, ite_eq_left hHitNe0]
        obtain ⟨vE, hvL, hvEqv⟩ := hCok.2 s hs hst kE hkL
          (v2Obs_eqv_whnfCacheInert (lkExpr_eqv_symm _ _ hkEqv) hIn)
        have hvR : HeapReach H (rcSupp Rall) s.val := TwoZoneReach.root (by
          have hpos := (v2Obs_fb2_bagOfMapSlots_pos hs hst).2
          have hle := hBagC3 s.val; unfold LkDecodeExprMapData.bag at hle; unfold rcSupp; omega)
        refine ⟨fun () m4 => LkHeapLeOn (fun _ => True) H (H.incAtN s.val 1) ∧
            v2HeapInv (H.incAtN s.val 1) (rcAdd1 Rall s.val) ∧
            (LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
              td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m4,
          hInc (s.val, ()) m3 _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH hvL)
            (Or.inr (Or.inr hvR)) (by fperm hm3) fun m4 hSub4 hInv4 hm4 =>
              ⟨hSub4, hInv4, by fperm hm4⟩), ?_⟩
        rintro ⟨⟩ m4 ⟨hSub4, hInv4, hm4⟩
        have hEnv4 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
          (lkDecodePreservesOn_of_heapLeOn (hSub4.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
          hInv4.1.1
        have hTc4 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
          (lkDecodePreservesOn_of_heapLeOn (hSub4.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
        have hCok4 := v2Obs_tcWhnfOk_mono (R := R) hTc hInv4.1.1
          (hSub4.anti fun _ _ => trivial) hCok
        exact ⟨fuel, H.incAtN s.val 1, ext, td, hSub4.anti fun _ _ => trivial, fun _ _ h _ => h,
          hSplit, hEnv4, hTc4, rfl,
          fb2_tdPres_of_same (R := R) (hSub4.anti fun _ _ => trivial), hCok4,
          hInvInc hHitNe0 ▸ hInv4,
          fun q c hq mx hmx => hFr q c hq mx (by
            have h1 := fb2_tc_env_mem_swap (HA := H.incAtN s.val 1) (HB := H) (by fperm hmx)
            fperm h1),
          by have h1 := fb2_tc_env_mem_swap (HA := H) (HB := H.incAtN s.val 1) (by fperm hm4)
             fperm h1,
          Or.inl ⟨rfl, hHitNe0, rfl, vE,
            liveExprIn_mono_on (hSub4.anti fun _ _ => trivial) (heapClosed_reach H _) hvR hvL,
            v2Obs_eqv_trans (lkExpr_eqv_symm _ _ hkEqv) hvEqv⟩⟩
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn.elim
  · rintro ⟨ok, r, err, ⟨⟩⟩ m' ⟨fuel', H', ext', td', hle', hKeep', hSpl', hEnv', hTc', hNg', hc1',
      hCok', hInv', hFr', hm', hRes⟩
    rcases hRes with ⟨rfl, hrNe, rfl, rE, hrL, hEqv⟩ | ⟨rfl, rfl, herrNe⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m'' => m' = m'', hDec1 (rt, 1#64, ()) m' _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m'' rfl
      exact hQ r 0#32 fuel' H' ext' td' m' hle' hKeep' hSpl' hEnv' hTc' hNg' hc1' hCok' hInv'
        (fun q c hq mx hmx => hFr' q c hq mx (by unfold F; fperm hmx))
        (by unfold F at hm'; fperm hm') (Or.inl ⟨hrNe, rfl, rE, hrL, hEqv⟩)
    · simp only [↓reduceIte]
      refine ⟨err, _, by unfold sfTcMem sfKernelDiagMem at hm'; fperm hm', ?_⟩
      dsimp only; rw [ite_eq_right (fun h => herrNe h.1)]
      exact hQ 0#64 err fuel' H' ext' td' m' hle' hKeep' hSpl' hEnv' hTc' hNg' hc1' hCok' hInv'
        (fun q c hq mx hmx => hFr' q c hq mx (by unfold F; fperm hmx))
        (by unfold F at hm'; fperm hm') (Or.inr ⟨rfl, herrNe⟩)

public section

/-- Compiled `lk_tc_whnf` on any WHNF-inert expression (also preserving `td'.c1 = td.c1`!). -/
theorem v2Obs_fb2_lkTcWhnf_inert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 14 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt pool envRaw stRaw tc e lh ln lp lps fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag} {eE : LkExpr}
    {Freg Fout : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hCok : v2ObsTcCachesOk H ed lctxN td)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (hFr : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout))
    (htc8 : tc + 8#64 ≠ 0#64) (hfuel : 2 ≤ fuel.toNat)
    (he : LiveExprIn H e eE) (hIn : v2ObsWhnfInert H ed eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m)
    (hQ : ∀ (r : BitVec 64) (err : BitVec 32) (fuel' : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' →
      (∀ q c, ext q = some c → q ≠ td.c3.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed →
      sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngIdx = td.ngIdx →
      td'.c1 = td.c1 ∧ LkHeapLeOn (HeapReach H (rcSupp td.c1.bag)) H H' →
      v2ObsTcCachesOk H' ed lctxN td' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) ∨
       (r = 0#64 ∧ err ≠ 0#32)) →
      Q (r, ()) m') :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_whnf" t2 [i64] (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  fb2_lkTcWhnf_whnfOk api ro hk hmb hEnv hTc hVer hLctx hAllCd (v2Obs_tcCachesOk_to_whnfOk hCok)
    hInv hSplit hFr htc8 hfuel he hIn heR hm
    fun r err fuel' H' ext' td' m' hle hKeep hSpl hEnv' hTc' hNg hPres _ hInv' hFr' hm' hRes =>
      hQ r err fuel' H' ext' td' m' hle hKeep hSpl hEnv' hTc' hNg
        ⟨hPres.2.1, hPres.2.2.2.2.2.2.2.2.1.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega⟩
        (fb2_cachesOk_of_tdPres hTc hLctx hInv'.1.1 hle hPres hCok)
        hInv' hFr' hm' hRes

end

/-! ## 2. Public Exports: `v2Obs_whnfInert_of_canon`, `v2Obs_whnfInert_whnfReady_of_canon`, &
  Stage-3 Positivity WHNF -/

private theorem fb2_whnfInert_canon_gen
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {P : LkHeapMap → LkDecodeTcStateData → Prop}
    (hPtoWhnf : ∀ Hx tdx, P Hx tdx → v2ObsTcWhnfOk Hx ed tdx)
    (hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1)
    (hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
      P H1 td1 → P H2 td1)
    (hPpres : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 td2 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R1)))) H1 H2 →
      fb2WhnfTdPres eE H1 H2 td1 td2 → v2ObsTcWhnfOk H2 ed td2 → P H1 td1 → P H2 td2)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE) (hIn : v2ObsWhnfInert H ed eE)
    (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hRdy : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H td)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
      P H' td' →
      (r = 0#64 → tmpErr' ≠ 0#32) →
      (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) →
      Q (r, ()) m') :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
      (st, e, ()) m Q X := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  have hAlloc := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk14 : minFloor + 14 * stepCost ≤ maxB := by
    have h1 : 14 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  refine hSound (st, e, ()) m Q X ?_
  dsimp only [v2IndTcWhnfSpec, v2IndTcExprWrapSpec]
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
  refine ⟨_, v2Obs_fb_allocTc_all5Clean_step_gen (P := P)
    hAlloc hPre0 hRdy hPcl
    (fun _ _ _ hTc hLc hWf hle hCok => hPmono hTc hLc hWf hle hCok)
    (fun H1 td1 m1 hPost1 hRdy1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hCok1 hInv1 hSplit1 hFr1 hm1 => ?_),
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
    exact hQ 0#64 15#32 H1 ext td1 m2 hPost2 hRdy1 (fun _ => by decide) (fun h => absurd rfl h)
  · dsimp only; rw [ite_eq_right htcNe]
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    have hAllCd1 : v2ObsLctxAllCdecl H1 lctxN :=
      v2Obs_lctxAllCdecl_mono hle01 hPre0.2.2.2.2.2.2.2.1
        (fun hne => by
          cases hPre0.2.2.2.2.2.2.2.1 with
          | nil => exact absurd rfl hne
          | cons _ hc _ _ =>
            exact TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)) hAllCd
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have hIn1 : v2ObsWhnfInert H1 ed eE :=
      v2Obs_whnfInert_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hPre0.2.2.2.1 hInv1.1.1 hle01 hIn
    have heR1 : HeapReach H1 (rcSupp Rbase) e :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hx => TwoZoneReach.root hx) e heR
    have hInv1' : v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        rest))) =
          bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh)
            rest))) := by
        funext q; unfold bagAdd; omega
      exact hEq ▸ hInv1
    have hWhnfCall : Γc "lk_tc_whnf" t2 [i64] (tcRaw, e, ()) m1
        (fun r m2 => ∃ err2 fuel2 H2 ext2 td2,
          LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 ∧
          (∀ q c, ext1 q = some c → q ≠ td1.c3.es → ext2 q = some c) ∧
          v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
          td2.ngIdx = td1.ngIdx ∧ P H2 td2 ∧
          v2HeapInv H2 (bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest))))) ∧
          LkExtFramed ext2
            (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
               err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
             td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
              err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 ∧
          ((r.1 ≠ 0#64 ∧ err2 = 0#32 ∧ ∃ rE, LiveExprIn H2 r.1 rE ∧ eE.eqv rE = true) ∨
           (r.1 = 0#64 ∧ err2 ≠ 0#32))) (fun _ _ _ _ => False) := by
      have hInL2 : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
        List.mem_map_of_mem hMemLk
      have hNotPre : "lk_tc_whnf" ∉ sfV2IndPreFns.map Fn.name := by decide
      refine v2Obs_fb2_lift_l2_to_canon (as := t2) (bs := [i64])
        (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
          lkSfAccHookMod.fns) (minFloor + 14 * stepCost) "lk_tc_whnf" t2 [i64] xs m' Q'
          (fun _ _ _ _ => False))
        deps hL2Sub ro hL1Le hInL2 hNotPre (fun _ _ _ _ h => h)
        (fun xs m' Q' _ hs => deps.hSemPlainXMono _
          (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
          (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
            (api.hbmono _ (minFloor + 14 * stepCost) maxB hk14 _ _ _ _ _ _ _ hs)))
        (tcRaw, e, ()) m1 _ _ ?_
      refine fb2_lkTcWhnf_whnfOk (R := bagAdd (v2BagOfOptPtr lh) rest)
        (Freg := region (tcRaw + 120#64) (tcCap - 120))
        (Fout := v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)
        api ro (Nat.le_refl _) hk14
        hEnv1 hTc1 hVer1 hLctx1 hAllCd1 (hPtoWhnf H1 td1 hCok1) hInv1' hSplit1
        (fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx))
        htc8 (by decide)
        he1 hIn1 (heapReach_mono_roots (fun q hq => by
          simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR1)
        (by fperm hm1)
        fun r err2 fuel2 H2 ext2 td2 m2 hle12 hKeep12 hSpl2 hEnv2 hTc2 hNg2 hTdP2 hCok2 hInv2 hFr2
          hm2 hRes =>
          ⟨err2, fuel2, H2, ext2, td2,
           hle12.anti fun q hq => heapReach_mono_roots (fun x hx => by
             simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq,
           hKeep12, hSpl2, hEnv2, hTc2, hNg2,
           hPpres hTc1 hLctx1 hInv2.1.1 hle12 hTdP2 hCok2 hCok1, hInv2,
           fun q c hq mx hmx => hFr2 q c hq mx (by fperm hmx), by fperm hm2, hRes⟩
    refine ⟨_, hWhnfCall, fun r m2 ⟨err2, fuel2, H2, ext2, td2, hle12, hKeep12, hSpl2, hEnv2, hTc2,
      hNg2, hCok2, hInv2, hFr2, hm2, hRes⟩ => ?_⟩
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    have hKeepRaw12 : ∀ q c,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
        ext1 q = some c → ext2 q = some c := by
      intro q c hK hq1
      by_cases hqc3 : q = td1.c3.es
      · subst hqc3
        by_cases h0 : td1.c3.es = 0#64
        · exact absurd h0 (fb2_ext_some_ne0 (by fperm hm1) hq1)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm1
            fperm hm1 : (td1.c3.mem (H1, ext1) (stRaw + 112#64) ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
                sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                  0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
                cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                td1.c0.mem (H1, ext1) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext1) (stRaw + 64#64) ⋆
                td1.c2.mem (H1, ext1) (stRaw + 88#64) ⋆ td1.c4.mem (H1, ext1) (stRaw + 136#64) ⋆
                td1.s0.mem (H1, ext1) (stRaw + 160#64) ⋆ td1.s1.mem (H1, ext1) (stRaw + 184#64) ⋆
                cell64 (stRaw + 208#64) td1.envVer ⋆ ed.mem (H1, ext1) envRaw ⋆
                region (tcRaw + 120#64) (tcCap - 120) ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1)
          have hInC : td1.c3.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc1.2.2.2.2.2.2.1 h0 hmC
          have hInR : td1.c3.es ∈ mRest := by
            rcases hK with hEq | hEq | hEq | ⟨hneE, hEq⟩ | hF'
            · rw [hEq]; exact sep_mem_of_left (by
                unfold sfTcMem at hmRest; fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; exact sep_mem_of_left (by fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_base_in_mem hEnv1 hmE)
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv1 hneE hmE)
            · obtain ⟨mO, _, huO, _, hmO, _⟩ := sep_iff.mp (by fperm hmRest :
                (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mRest)
              rw [← huO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hF' mO hmO)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
      · exact hKeep12 q c hq1 hqc3
    have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2) Rbase
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨⟨fun p v hp hden => lkDecodeDenNz_mono_on hle12 (heapClosed_reach H1 _)
          (TwoZoneReach.root hp) hden,
        fun q sz tok hK hraw1 => ⟨hKeepRaw12 q tok hK hraw1.1, hraw1.2⟩⟩, hle12⟩
    have hAr2 : v2EnvRecArityOk (H2, ext2) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv1 hAr1 hInv2.1.1 hle12
    have hBag2Swap : bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest)))) =
        bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64)
          (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      funext q; simp only [v2BagOfTcTmp, v2BagOfOptPtr, bagAdd, bagEmpty, ↓reduceIte]; omega
    have hLctx2 : LiveLctxChainMemSafe H2 lctxN lh := by
      cases hLctx1 with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact liveLctxChainMemSafe_mono_on hle12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [Rbase, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)) (.cons hnin hc hent htl)
    refine ⟨_, v2Obs_fb_freeTc_post_step_gen (P := P)
      hFree htcNe hcap120 htcFit hextNone rfl hle01 hPres12 hSpl2 hEnv2 hTc2 hAr2
      (by rw [hNg2]; exact hNg1) hPre0.2.2.2.2.2.2.2.1 hCok2
      (fun _ _ hWf hle hCok => hPmono hTc2 hLctx2 hWf
        (hle.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                               omega) hCok)
      (hBag2Swap ▸ hInv2) hFr2 hm2
      (fun H3 m3 hle23 hPost3 hRdy3 => ?_), fun _ _ h => h⟩
    refine v2Obs_fb2_exprTail_step hErrMap hPost3 hRdy3
      (hRes.imp (fun h => ⟨h.1, h.2.1⟩) id)
      (fun rOut teOut m4 hPost4 hRdy4 h0 hne => ?_)
    refine hQ rOut teOut H3 (AllocMap.erase ext2 tcRaw) td2 m4 hPost4 hRdy4 h0 fun hrNe => ?_
    obtain ⟨rfl, rfl⟩ := hne hrNe
    rcases hRes with ⟨_, _, rE, hrL2, hEqv⟩ | ⟨hr0, _⟩
    · refine ⟨rfl, rE, liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hrNe, ↓reduceIte, bagSingle]; omega)) hrL2,
            hEqv⟩
    · exact absurd hr0 hrNe

public section

/-- `c2`/`c3`-only compiled WHNF-inert spec (`v2ObsTcWhnfReady`, independent of `td.c1`!). -/
@[expose] def v2ObsWhnfInertC23Spec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsWhnfInert H ed eE ∧
      v2ObsLctxAllCdecl H lctxN ∧ v2ObsTcWhnfReady H envRaw ed td ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        v2ObsTcWhnfReady H' envRaw ed td' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) →
        Q (r, ()) m'

/-- **`c2`/`c3`-Only Compiled WHNF-Inert Discharge (`v2Obs_whnfInert_whnfReady_of_canon`):**
unconditionally discharges `v2ObsWhnfInertC23Spec rt pool` on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO `td.c1` / `v2ObsC1FreshAt`
dependency**! -/
theorem v2Obs_whnfInert_whnfReady_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfInertC23Spec rt pool) := by
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, eE, F,
     hPre, he, hIn, hAllCd, hRdy, heR, hQ⟩
  exact fb2_whnfInert_canon_gen (P := fun Hx tdx => v2ObsTcWhnfOk Hx ed tdx)
    deps api hL2Sub ro rt pool hL1Le hB128
    (fun _ _ h => h) (fun _ _ _ _ _ _ hc2 hc3 _ _ _ => v2Obs_tcWhnfOk_of_cleared hc2 hc3)
    (fun hTc _ hWf hle hCok => v2Obs_tcWhnfOk_mono hTc hWf hle hCok)
    (fun _ _ _ _ _ hCok _ => hCok) hPre he hIn hAllCd hRdy heR
    (fun r te' H' ext' td' m' hp hc => hQ r te' H' ext' td' m' hp (Or.inr hc))

/-- `c2`/`c3` + all-5-cache `.letE`-free compiled WHNF-inert spec (`v2ObsTcWhnfNoLetReady`). -/
@[expose] def v2ObsWhnfInertNoLetSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsWhnfInert H ed eE ∧ v2ObsExprNoLet eE = true ∧
      v2ObsLctxAllCdecl H lctxN ∧ v2ObsTcWhnfNoLetReady H envRaw ed td ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        v2ObsTcWhnfNoLetReady H' envRaw ed td' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) →
        Q (r, ()) m'

/-- **Compiled WHNF-Inert + All-5-Cache `.letE`-Free Discharge
(`v2Obs_whnfInert_whnfNoLetReady_of_canon`):**
unconditionally discharges `v2ObsWhnfInertNoLetSpec rt pool` on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2Obs_whnfInert_whnfNoLetReady_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfInertNoLetSpec rt pool) := by
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, eE, F,
     hPre, he, hIn, hNoLet, hAllCd, hRdy, heR, hQ⟩
  exact fb2_whnfInert_canon_gen (P := fun Hx tdx => v2ObsTcWhnfNoLetOk Hx ed tdx)
    deps api hL2Sub ro rt pool hL1Le hB128
    (fun _ _ h => h.1)
    (fun _ _ _ _ hc0 hc1 hc2 hc3 hc4 _ _ => v2Obs_tcWhnfNoLetOk_of_cleared hc0 hc1 hc2 hc3 hc4)
    (fun hTc _ hWf hle hCok => v2Obs_tcWhnfNoLetOk_mono hTc hWf hle hCok)
    (fun hTc _ hWf _ hTdP hWhnf2 hCok =>
      ⟨hWhnf2, fb2_cachesNoLet_of_tdPres hTc hWf hNoLet hTdP hCok.2⟩)
    hPre he hIn hAllCd hRdy heR
    (fun r te' H' ext' td' m' hp hc => hQ r te' H' ext' td' m' hp (Or.inr hc))

/-- **Parametric Compiled WHNF-Inert + NoLet + Extra Cache Invariant `P` Discharge
(`v2Obs_whnfInert_whnfNoLetReady_P_of_canon`):**
threads ANY caller cache predicate `P` (satisfied by all-7 cleared caches `c0..c4, s0, s1`,
monotone under `LkHeapLeOn`, and preserved by `v2ObsWhnfTdPres`) across compiled
`lk_v2_ind_tc_whnf` on WHNF-inert inputs! -/
theorem v2Obs_whnfInert_whnfNoLetReady_P_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {P : LkHeapMap → LkDecodeTcStateData → Prop}
    (hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1)
    (hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
      P H1 td1 → P H2 td1)
    (hPpres : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 td2 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R1)))) H1 H2 →
      v2ObsWhnfTdPres eE H1 H2 td1 td2 → P H1 td1 → P H2 td2)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE) (hIn : v2ObsWhnfInert H ed eE) (hNoLet : v2ObsExprNoLet eE = true)
    (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hRdy : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ (v2ObsTcWhnfNoLetOk H ed td ∧ P H td))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
      (td'.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ (v2ObsTcWhnfNoLetOk H' ed td' ∧ P H' td')) →
      (td'.ngPfx = td.ngPfx ∧ LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H') →
      (r = 0#64 → tmpErr' ≠ 0#32) →
      (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) →
      Q (r, ()) m') :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
      (st, e, ()) m Q X :=
  fb2_whnfInert_canon_gen
    (P := fun Hx tdx => v2ObsTcWhnfNoLetOk Hx ed tdx ∧ P Hx tdx ∧
      tdx.ngPfx = td.ngPfx ∧ LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H Hx)
    deps api hL2Sub ro rt pool hL1Le hB128
    (fun _ _ h => h.1.1)
    (fun H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1 =>
      ⟨v2Obs_tcWhnfNoLetOk_of_cleared hc0 hc1 hc2 hc3 hc4,
       hPcl H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1, hNgEq, hLeNg⟩)
    (fun {H1 H2 _ td1 _} hTc hLc hWf hle hCok =>
      ⟨v2Obs_tcWhnfNoLetOk_mono hTc hWf hle hCok.1, hPmono hTc hLc hWf hle hCok.2.1,
       hCok.2.2.1, lkHeapLeOn_reach_trans hCok.2.2.2 (hCok.2.2.1 ▸ hle.anti fun _ =>
         heapReach_mono_roots fun q hq => by
           simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)⟩)
    (fun {H1 H2 _ td1 td2 _} hTc hLc hWf hle hTdP hWhnf2 hCok =>
      ⟨⟨hWhnf2, fb2_cachesNoLet_of_tdPres hTc hWf hNoLet hTdP hCok.1.2⟩,
       hPpres hTc hLc hWf hle hTdP hCok.2.1,
       hTdP.2.2.2.2.2.2.1.trans hCok.2.2.1,
       lkHeapLeOn_reach_trans hCok.2.2.2 (hCok.2.2.1 ▸ hTdP.2.2.2.2.2.2.2.2.1.anti fun _ =>
         heapReach_mono_roots fun q hq => by
           simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)⟩)
    hPre he hIn hAllCd (hRdy.imp_right fun ⟨hW, hP⟩ => ⟨hW, hP, rfl, LkHeapLeOn.refl _ H⟩) heR
    (fun r te' H' ext' td' m' hPost hOk h0 hne =>
      hQ r te' H' ext' td' m' hPost (Or.inr ⟨hOk.1, hOk.2.1⟩) hOk.2.2 h0 hne)

/-- **Compiled WHNF-Inert Discharge (`v2Obs_whnfInert_of_canon`):**
unconditionally discharges `v2ObsWhnfInertSpec rt pool` on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for ALL `4` WHNF-inert families
(easy tags `bvar`/`mvar`/`sort`/`forallE`/`lit`, non-let `.fvar`, `.lam`/non-def `.const`, and
non-def/rec/quot/nat `.app`), with **ZERO semantic TC hypotheses**! -/
theorem v2Obs_whnfInert_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfInertSpec rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  have hAlloc := v2Obs_canon_has_allocTc_clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk14 : minFloor + 14 * stepCost ≤ maxB := by
    have h1 : 14 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, eE, F,
     hPre, he, hIn, hAllCd, hRdy, heR, hQ⟩
  refine hSound (st, e, ()) m Q X ?_
  dsimp only [v2IndTcWhnfSpec, v2IndTcExprWrapSpec]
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
  refine ⟨_, v2Obs_fb_allocTc_clean_step hAlloc hPre0 hRdy
    (fun H1 td1 m1 hPost1 hRdy1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hCok1 hInv1 hSplit1 hFr1 hm1 => ?_),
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
    exact hQ 0#64 15#32 H1 ext td1 m2 hPost2 hRdy1 (fun _ => by decide) (fun h => absurd rfl h)
  · dsimp only; rw [ite_eq_right htcNe]
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    have hAllCd1 : v2ObsLctxAllCdecl H1 lctxN :=
      v2Obs_lctxAllCdecl_mono hle01 hPre0.2.2.2.2.2.2.2.1
        (fun hne => by
          cases hPre0.2.2.2.2.2.2.2.1 with
          | nil => exact absurd rfl hne
          | cons _ hc _ _ =>
            exact TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)) hAllCd
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have hIn1 : v2ObsWhnfInert H1 ed eE :=
      v2Obs_whnfInert_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hPre0.2.2.2.1 hInv1.1.1 hle01 hIn
    have heR1 : HeapReach H1 (rcSupp Rbase) e :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hx => TwoZoneReach.root hx) e heR
    have hInv1' : v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        rest))) =
          bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh)
            rest))) := by
        funext q; unfold bagAdd; omega
      exact hEq ▸ hInv1
    have hWhnfCall : Γc "lk_tc_whnf" t2 [i64] (tcRaw, e, ()) m1
        (fun r m2 => ∃ err2 fuel2 H2 ext2 td2,
          LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 ∧
          (∀ q c, ext1 q = some c → q ≠ td1.c3.es → ext2 q = some c) ∧
          v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
          td2.ngIdx = td1.ngIdx ∧ v2ObsTcCachesOk H2 ed lctxN td2 ∧
          v2HeapInv H2 (bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest))))) ∧
          LkExtFramed ext2
            (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
               err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
             td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
              err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 ∧
          ((r.1 ≠ 0#64 ∧ err2 = 0#32 ∧ ∃ rE, LiveExprIn H2 r.1 rE ∧ eE.eqv rE = true) ∨
           (r.1 = 0#64 ∧ err2 ≠ 0#32))) (fun _ _ _ _ => False) := by
      have hInL2 : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
        List.mem_map_of_mem hMemLk
      have hNotPre : "lk_tc_whnf" ∉ sfV2IndPreFns.map Fn.name := by decide
      refine v2Obs_fb2_lift_l2_to_canon (as := t2) (bs := [i64])
        (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
          lkSfAccHookMod.fns) (minFloor + 14 * stepCost) "lk_tc_whnf" t2 [i64] xs m' Q'
          (fun _ _ _ _ => False))
        deps hL2Sub ro hL1Le hInL2 hNotPre (fun _ _ _ _ h => h)
        (fun xs m' Q' _ hs => deps.hSemPlainXMono _
          (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
          (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
            (api.hbmono _ (minFloor + 14 * stepCost) maxB hk14 _ _ _ _ _ _ _ hs)))
        (tcRaw, e, ()) m1 _ _ ?_
      refine v2Obs_fb2_lkTcWhnf_inert (R := bagAdd (v2BagOfOptPtr lh) rest)
        (Freg := region (tcRaw + 120#64) (tcCap - 120))
        (Fout := v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)
        api ro (Nat.le_refl _) hk14
        hEnv1 hTc1 hVer1 hLctx1 hAllCd1 hCok1 hInv1' hSplit1
        (fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx))
        htc8 (by decide)
        he1 hIn1 (heapReach_mono_roots (fun q hq => by
          simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR1)
        (by fperm hm1)
        fun r err2 fuel2 H2 ext2 td2 m2 hle12 hKeep12 hSpl2 hEnv2 hTc2 hNg2 _ hCok2 hInv2 hFr2 hm2
          hRes =>
          ⟨err2, fuel2, H2, ext2, td2,
           hle12.anti fun q hq => heapReach_mono_roots (fun x hx => by
             simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq,
           hKeep12, hSpl2, hEnv2, hTc2, hNg2, hCok2, hInv2,
           fun q c hq mx hmx => hFr2 q c hq mx (by fperm hmx), by fperm hm2, hRes⟩
    refine ⟨_, hWhnfCall, fun r m2 ⟨err2, fuel2, H2, ext2, td2, hle12, hKeep12, hSpl2, hEnv2, hTc2,
      hNg2,
        hCok2, hInv2, hFr2, hm2, hRes⟩ => ?_⟩
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    have hKeepRaw12 : ∀ q c,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
        ext1 q = some c → ext2 q = some c := by
      intro q c hK hq1
      by_cases hqc3 : q = td1.c3.es
      · subst hqc3
        by_cases h0 : td1.c3.es = 0#64
        · exact absurd h0 (fb2_ext_some_ne0 (by fperm hm1) hq1)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm1
            fperm hm1 : (td1.c3.mem (H1, ext1) (stRaw + 112#64) ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
                sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                  0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
                cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                td1.c0.mem (H1, ext1) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext1) (stRaw + 64#64) ⋆
                td1.c2.mem (H1, ext1) (stRaw + 88#64) ⋆ td1.c4.mem (H1, ext1) (stRaw + 136#64) ⋆
                td1.s0.mem (H1, ext1) (stRaw + 160#64) ⋆ td1.s1.mem (H1, ext1) (stRaw + 184#64) ⋆
                cell64 (stRaw + 208#64) td1.envVer ⋆ ed.mem (H1, ext1) envRaw ⋆
                region (tcRaw + 120#64) (tcCap - 120) ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1)
          have hInC : td1.c3.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc1.2.2.2.2.2.2.1 h0 hmC
          have hInR : td1.c3.es ∈ mRest := by
            rcases hK with hEq | hEq | hEq | ⟨hneE, hEq⟩ | hF'
            · rw [hEq]; exact sep_mem_of_left (by
                unfold sfTcMem at hmRest; fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; exact sep_mem_of_left (by fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_base_in_mem hEnv1 hmE)
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv1 hneE hmE)
            · obtain ⟨mO, _, huO, _, hmO, _⟩ := sep_iff.mp (by fperm hmRest :
                (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mRest)
              rw [← huO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hF' mO hmO)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
      · exact hKeep12 q c hq1 hqc3
    have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2) Rbase
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨⟨fun p v hp hden => lkDecodeDenNz_mono_on hle12 (heapClosed_reach H1 _)
          (TwoZoneReach.root hp) hden,
        fun q sz tok hK hraw1 => ⟨hKeepRaw12 q tok hK hraw1.1, hraw1.2⟩⟩, hle12⟩
    have hAr2 : v2EnvRecArityOk (H2, ext2) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv1 hAr1 hInv2.1.1 hle12
    have hBag2Swap : bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest)))) =
        bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64)
          (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      funext q; simp only [v2BagOfTcTmp, v2BagOfOptPtr, bagAdd, bagEmpty, ↓reduceIte]; omega
    refine ⟨_, v2Obs_fb_freeTc_post_step hFree htcNe hcap120 htcFit hextNone rfl hle01 hPres12
      hSpl2 hEnv2 hTc2 hAr2 (by rw [hNg2]; exact hNg1) hPre0.2.2.2.2.2.2.2.1 hCok2
      (hBag2Swap ▸ hInv2) hFr2 hm2
      (fun H3 m3 hle23 hPost3 hRdy3 => ?_), fun _ _ h => h⟩
    refine v2Obs_fb2_exprTail_step hErrMap hPost3 hRdy3
      (hRes.imp (fun h => ⟨h.1, h.2.1⟩) id)
      (fun rOut teOut m4 hPost4 hRdy4 h0 hne => ?_)
    refine hQ rOut teOut H3 (AllocMap.erase ext2 tcRaw) td2 m4 hPost4 hRdy4 h0 fun hrNe => ?_
    obtain ⟨rfl, rfl⟩ := hne hrNe
    rcases hRes with ⟨_, _, rE, hrL2, hEqv⟩ | ⟨hr0, _⟩
    · refine ⟨rfl, rE, liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hrNe, ↓reduceIte, bagSingle]; omega)) hrL2,
            hEqv⟩
    · exact absurd hr0 hrNe

/-- WHNF-inert Stage-3 positivity reflection spec for `lk_v2_ind_tc_whnf`: strengthens
`v2ObsWhnfPosSpec` ONLY with the pure data invariant `v2ObsWhnfInert ∧ v2ObsLctxAllCdecl ∧
v2ObsTcCachesReady` — discharged unconditionally with **ZERO `hNonEasy`**! -/
@[expose] def v2ObsWhnfPosInertSpec (envInd : Spec.VEnv) (lkenvTmp : LkEnv) (lps : List LkName)
    (vd0 : VInductDecl) (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, cur, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (te : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (Δ : VLCtx) (curE : LkExpr) (curV : VExpr)
      (curFi : Nat) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m ∧
      LiveExprIn H cur curE ∧
      HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur ∧
      TrExprS envInd lkenvTmp lps Δ curE curV ∧
      (v2ObsWhnfInert H envData curE ∧ v2ObsLctxAllCdecl H lctxN ∧
        v2ObsTcCachesReady H envRaw envData lctxN td) ∧
      ∀ (w : BitVec 64) (m1 : Mem 64),
        (w ≠ 0#64 → ∀ (te1 : BitVec 32) (H1 : LkHeapMap) (ext1 : AllocMap)
            (td1 : LkDecodeTcStateData) (wE : LkExpr) (wV : VExpr),
          v2IndTcPost st rt pool envRaw stRaw lh ln w te1 H H1 ext ext1 envData td1 lctxN
            rest F m1 →
          LiveExprIn H1 w wE → TrExprS envInd lkenvTmp lps Δ wE wV →
          vd0.IsPosField curFi wV → vd0.IsPosField curFi curV) →
        Q (w, ()) m1

/-- **Unconditional Stage-3 WHNF-Inert Positivity Discharge (`v2Obs_whnfPosInert_of_canon`):**
discharges `v2ObsWhnfPosInertSpec` directly from `v2Obs_whnfInert_of_canon` + `v2Obs_eqv_trExprS`
with **ZERO `hNonEasy`**! -/
theorem v2Obs_whnfPosInert_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    {vd0 : VInductDecl} {rt pool : BitVec 64}
    (hTrDet : ∀ {Δ e v1 v2},
      TrExprS envInd lkenvTmp lps Δ e v1 → TrExprS envInd lkenvTmp lps Δ e v2 → v1 = v2) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfPosInertSpec envInd lkenvTmp lps vd0 rt pool) := by
  have hWhnfIn := v2Obs_whnfInert_of_canon deps api hL2Sub ro rt pool hL1Le hB128
  rintro ⟨st, cur, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, Δ, curE, curV, curFi, F,
     hPre, hCurL, hCurR, hCurTr, ⟨hIn, hAllCd, hRdy⟩, hQ⟩
  refine hWhnfIn (st, cur, ()) m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, curE, F,
     hPre, hCurL, hIn, hAllCd, hRdy, hCurR, fun w te1 H1 ext1 td1 m1 hPost _ _ hne =>
       hQ w m1 fun hw0 _ H1' _ _ wE wV hPost' hwL hwTr hwPos => ?_⟩
  obtain ⟨_, wE1, hwL1, hEqv⟩ := hne hw0
  have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hPost.2.2.2.2.2.2.2.2.2)
    hPost.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hLh1' := lkTwoZoneExt_to_liveHeapInv (by fperm hPost'.2.2.2.2.2.2.2.2.2)
    hPost'.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hEqE : wE = wE1 := v2Obs_liveHeapInv_expr_det hLh1' hLh1 hwL hwL1
  subst hEqE
  have hTrCur : TrExprS envInd lkenvTmp lps Δ curE wV :=
    v2Obs_eqv_trExprS (lkExpr_eqv_symm _ _ hEqv) hwTr
  exact (hTrDet hTrCur hCurTr) ▸ hwPos

end

#assert_std3 v2ObsWhnfTdPres
#assert_std3 v2Obs_fb2_lkTcWhnf_inert
#assert_std3 v2ObsWhnfInertC23Spec
#assert_std3 v2Obs_whnfInert_whnfReady_of_canon
#assert_std3 v2ObsWhnfInertNoLetSpec
#assert_std3 v2Obs_whnfInert_whnfNoLetReady_of_canon
#assert_std3 v2Obs_whnfInert_whnfNoLetReady_P_of_canon
#assert_std3 v2Obs_whnfInert_of_canon
#assert_std3 v2ObsWhnfPosInertSpec
#assert_std3 v2Obs_whnfPosInert_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2
