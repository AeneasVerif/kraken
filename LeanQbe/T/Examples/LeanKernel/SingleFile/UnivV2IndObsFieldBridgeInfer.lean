/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Compiled `.fvar`-Infer Discharge
  (`SingleFile/UnivV2IndObsFieldBridgeInfer`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_inferFvar_of_canon`:** unconditionally discharges `v2ObsInferFvarSpec rt pool` on real
   compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for every live `.fvar fid` bound
   in `lctxN` (including both `c1` cache-hit and `lean__tc_infer_fvar` + `c1` cache-insert paths),
   with **ZERO semantic TC hypotheses**!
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
    throwError "SingleFile.UnivV2IndObsFieldBridgeInfer leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeInfer

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.State TypeChecker.LocalCtxProofs TypeChecker.Infer TypeChecker.Engine
  TypeChecker.EngineProofs TypeChecker.EngineWpState TypeChecker.EngineWpCore
  TypeChecker.EngineWpCore2 TypeChecker.EngineWpFullRec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH lkExprTag liveExprIn_lkObjTagSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp liveExprIn_ne_zero liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFinalCloseTcBridge (v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeWhnf
open UnivV2IndObsFieldBridgeWhnf2a
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

private theorem fi_extFramed_of_split_tc {ext : AllocMap} {tc stRaw rt pool envRaw : BitVec 64}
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

private theorem fi_ext_some_ne0 {rt p : BitVec 64} {c : Nat} {H : LkHeapMap} {ext : AllocMap}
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

/-! ## 1. `c1` Cache-Buffer Update & `.fvar` Type Uniqueness -/

private theorem fi_cacheBuf_upd_c1 {td : LkDecodeTcStateData} {c1' : LkDecodeExprMapData}
    {q : BitVec 64} {c : Nat}
    (hDisj : c1'.es ≠ 0#64 →
      (td.c0.es ≠ 0#64 → c1'.es ≠ td.c0.es) ∧ (td.c2.es ≠ 0#64 → c1'.es ≠ td.c2.es) ∧
      (td.c3.es ≠ 0#64 → c1'.es ≠ td.c3.es) ∧ (td.c4.es ≠ 0#64 → c1'.es ≠ td.c4.es) ∧
      (td.s0.es ≠ 0#64 → c1'.es ≠ td.s0.es) ∧ (td.s1.es ≠ 0#64 → c1'.es ≠ td.s1.es))
    (h : (c1'.es ≠ 0#64 ∧ q = c1'.es ∧ c1'.tokEs = some c) ∨
         ((td.c1.es ≠ 0#64 → q ≠ td.c1.es) ∧ v2TcCacheBufs td q = some c)) :
    v2TcCacheBufs { td with c1 := c1' } q = some c := by
  have stepIn : ∀ {a : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (es ≠ 0#64 ∧ q = es ∧ tok = some c) ∨ ((es ≠ 0#64 → q ≠ es) ∧ a q = some c) →
      (if es = 0#64 then a else
        match tok with | some k => AllocMap.insert a es k | none => a) q = some c :=
    fun h1 => v2Obs_fb2_cacheBuf_ins.mpr (h1.imp id fun ⟨hn, ha⟩ => ⟨fun h0 _ => hn h0, ha⟩)
  unfold v2TcCacheBufs at h ⊢; dsimp only
  rcases h with ⟨h0, rfl, htk⟩ | ⟨hne1, hb⟩
  · obtain ⟨_, hn2, hn3, hn4, hns0, hns1⟩ := hDisj h0
    exact stepIn (Or.inr ⟨hns1, stepIn (Or.inr ⟨hns0, stepIn (Or.inr ⟨hn4,
      stepIn (Or.inr ⟨hn3, stepIn (Or.inr ⟨hn2, stepIn (Or.inl ⟨h0, rfl, htk⟩)⟩)⟩)⟩)⟩)⟩)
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
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with ⟨h10, hq1, _⟩ | ⟨_, hb⟩; exact absurd hq1 (hne1 h10)
    rcases v2Obs_fb2_cacheBuf_ins.mp hb with ⟨h00, hq0, htk0⟩ | ⟨_, hb0⟩
    · exact stepIn (Or.inr ⟨fun h10 hEq => (hDisj h10).1 h00 (hEq.symm.trans hq0),
        stepIn (Or.inl ⟨h00, hq0, htk0⟩)⟩)
    · simp [AllocMap.empty] at hb0

private theorem fi_lctx_nodes_reach {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {S : BitVec 64 → Prop} (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hLhR : lh ≠ 1#64 → HeapReach H S lh) : ∀ p ∈ lctxN, HeapReach H S p := by
  induction hLctx with
  | nil => intro _ h; cases h
  | cons _ hc _ hrest ih =>
    intro p hp
    have hqR := hLhR fun h => by subst h; exact absurd hc.2.1 (by decide)
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hqR
    · exact ih (fun _ => TwoZoneReach.step hqR (Or.inl ⟨0, _, _, hc, by simp⟩)) p htl

private theorem fi_lctx_back_entry {H0 H1 : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {S : BitVec 64 → Prop} (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) (hWf1 : LkHeapWf H1)
    (hLctx : LiveLctxChainMemSafe H0 lctxN lh) (hLhR : lh ≠ 1#64 → HeapReach H0 S lh)
    {p dp np ip fp up tp : BitVec 64} {scP scD : List UInt8} {fid : LkName}
    (hp : p ∈ lctxN)
    (hcP : LkTwoZoneCtor H1 LkPersistMap.empty p 0 [dp, np] scP)
    (hcD : LkTwoZoneCtor H1 LkPersistMap.empty dp 0 [ip, fp, up, tp] scD)
    (hFp : LiveNameIn H1 fp fid) :
    ∃ dp0 np0 scP0 ip0 fp0 up0 tp0 scD0,
      LkTwoZoneCtor H0 LkPersistMap.empty p 0 [dp0, np0] scP0 ∧
      LiveLctxEntryMemSafe H0 dp0 fid ∧
      LkTwoZoneCtor H0 LkPersistMap.empty dp0 0 [ip0, fp0, up0, tp0] scD0 ∧
      dp0 = dp ∧ fp0 = fp ∧ tp0 = tp ∧ LiveNameIn H0 fp0 fid ∧
      (∀ tyE, LiveExprIn H1 tp tyE → LiveExprIn H0 tp0 tyE) := by
  have hP0 := fi_lctx_nodes_reach hLctx hLhR p hp
  have hEnt0 : ∃ dp0 np0 sc0 fid0, LkTwoZoneCtor H0 LkPersistMap.empty p 0 [dp0, np0] sc0 ∧
      LiveLctxEntryMemSafe H0 dp0 fid0 := by
    have go : ∀ {ns : List (BitVec 64)} {q : BitVec 64}, LiveLctxChainMemSafe H0 ns q → p ∈ ns →
        ∃ dp0 np0 sc0 fid0, LkTwoZoneCtor H0 LkPersistMap.empty p 0 [dp0, np0] sc0 ∧
          LiveLctxEntryMemSafe H0 dp0 fid0 := by
      intro ns; induction ns with
      | nil => intro _ _ h; cases h
      | cons nd tl ih =>
        intro q hch hm; cases hch with
        | cons _ hc hent hrest =>
          rcases List.mem_cons.mp hm with rfl | htl; exact ⟨_, _, _, _, hc,
            hent⟩; exact ih hrest htl
    exact go hLctx hp
  obtain ⟨dp0, np0, sc0, fid0, hcP0, hent0⟩ := hEnt0
  have hcP1 := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hP0 hcP0
  have hdpEq : dp0 = dp := by
    rcases hcP1.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
    · rcases hcP.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
      · cases hpe
    · cases hpe
  have hRdp : HeapReach H0 S dp0 := TwoZoneReach.step hP0 (Or.inl ⟨0, [dp0, np0], _, hcP0, by simp⟩)
  rcases hent0 with ⟨ip0, fp0, up0, tp0, idx0, un0, ty0, bi0, hcD0, hIdx0, hFp0, hUp0, hTp0⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hcD0, _⟩
  · have hcD1 := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRdp hcD0
    have ⟨hfpEq, htpEq⟩ : fp0 = fp ∧ tp0 = tp := by
      rcases hcD1.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
      · rcases (hdpEq ▸ hcD).2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
          injection hp2 with hobs _; injection hobs with _ h1; injection h1 with h2 h3
          injection h3 with _ h4; injection h4 with h5 _; exact ⟨h2, h5⟩
        · cases hpe
      · cases hpe
    have hFidEq := liveNameIn_func hWf1
      (liveNameIn_mono_on hle (heapClosed_reach H0 _)
        (TwoZoneReach.step hRdp (Or.inl ⟨0, [ip0, fp0, up0, tp0], _, hcD0, by simp⟩)) hFp0)
      (hfpEq ▸ hFp)
    exact ⟨dp0, np0, sc0, ip0, fp0, up0, tp0, _, hcP0,
      Or.inl ⟨ip0, fp0, up0, tp0, idx0, un0, ty0, bi0, hcD0, hIdx0, hFidEq ▸ hFp0, hUp0, hTp0⟩,
      hcD0, hdpEq, hfpEq, htpEq, hFidEq ▸ hFp0,
      fun tyE hTp1 => by
        have hTyEq := liveExprIn_func hWf1
          (liveExprIn_mono_on hle (heapClosed_reach H0 _)
            (TwoZoneReach.step hRdp (Or.inl ⟨0, [ip0, fp0, up0, tp0], _, hcD0, by simp⟩)) hTp0)
          (htpEq ▸ hTp1)
        exact hTyEq ▸ hTp0⟩
  · exfalso
    have hcD1 := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRdp hcD0
    rcases hcD1.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩
    · rcases (hdpEq ▸ hcD).2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩
      · rw [ho1] at ho2; cases ho2; omega
      · cases hpe
    · cases hpe

private theorem fi_lctxFvarTy_unique {H0 H1 : LkHeapMap} {lctxN : List (BitVec 64)}
    {lh : BitVec 64} {S : BitVec 64 → Prop} {fid : LkName} {ty1 ty2 : LkExpr}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) (hWf0 : LkHeapWf H0) (hWf1 : LkHeapWf H1)
    (hLctx : LiveLctxChainMemSafe H0 lctxN lh) (hLhR : lh ≠ 1#64 → HeapReach H0 S lh)
    (hNoDup : v2ObsLctxNoDup H0 lctxN)
    (hTy0 : v2ObsLctxFvarTy H0 lctxN fid ty1) (hTy1 : v2ObsLctxFvarTy H1 lctxN fid ty2) :
    ty2 = ty1 := by
  obtain ⟨p1, dp1, np1, ip1, fp1, up1, tp1, _, _, _, hp1, hcP1, hcD1, _, hFp1, _, hTp1⟩ := hTy1
  obtain ⟨dp0, np0, scP0, ip0, fp0, up0, tp0, scD0, hcP0, hEnt0, hcD0, _, _, _, hFp0, hTpBack⟩ :=
    fi_lctx_back_entry hle hWf1 hLctx hLhR hp1 hcP1 hcD1 hFp1
  have hTp0 : LiveExprIn H0 tp0 ty2 := hTpBack ty2 hTp1
  obtain ⟨p2, dp2, np2, ip2, fp2, up2, tp2, idx2, un2, bi2, hp2, hcP2, hcD2, hIdx2, hFp2, hUp2,
    hTp2⟩ := hTy0
  have hpEq := hNoDup p1 hp1 p2 hp2 dp0 np0 scP0 dp2 np2 _ fid hcP0 hEnt0 hcP2
    (Or.inl ⟨ip2, fp2, up2, tp2, idx2, un2, ty1, bi2, hcD2, hIdx2, hFp2, hUp2, hTp2⟩)
  subst hpEq
  have hdpEq : dp0 = dp2 := by
    rcases hcP0.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hpe, _⟩
    · rcases hcP2.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hpe, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'; cases hp2'; rfl
      · cases hpe
    · cases hpe
  subst hdpEq
  have htpEq : tp0 = tp2 := by
    rcases hcD0.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hpe, _⟩
    · rcases hcD2.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hpe, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'; cases hp2'; rfl
      · cases hpe
    · cases hpe
  subst htpEq
  exact liveExprIn_func hWf0 hTp0 hTp2

private theorem fi_tc_env_mem_swap {HA HB : LkHeapMap} {ext : AllocMap}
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

private theorem fi_lctxFvarTy_back {H H8 : LkHeapMap} {lctxN : List (BitVec 64)}
    {lh : BitVec 64} {Rbase : Bag} {fid' : LkName} {tyE' : LkExpr}
    (hle08 : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H8)
    (hWf0 : LkHeapWf H) (hWf8 : LkHeapWf H8)
    (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp Rbase) lh)
    (hTy8 : v2ObsLctxFvarTy H8 lctxN fid' tyE') :
    v2ObsLctxFvarTy H lctxN fid' tyE' := by
  obtain ⟨p1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hp1, hcP1, hcD1, _, hFp1, _, hTp1⟩ :=
    hTy8
  obtain ⟨dp0, np0, _, ip0, fp0, up0, tp0, _, hcP0, _, hcD0, _, _, _, hFp0, hTpBack⟩ :=
    fi_lctx_back_entry hle08 hWf8 hLctx hLhR0 hp1 hcP1 hcD1 hFp1
  have hP0 := fi_lctx_nodes_reach hLctx hLhR0 p1 hp1
  have hEnt0 : ∃ dpA npA scA fidA, LkTwoZoneCtor H LkPersistMap.empty p1 0 [dpA, npA] scA ∧
      LiveLctxEntryMemSafe H dpA fidA := by
    have go : ∀ {ns : List (BitVec 64)} {q : BitVec 64}, LiveLctxChainMemSafe H ns q → p1 ∈ ns →
        ∃ dpA npA scA fidA, LkTwoZoneCtor H LkPersistMap.empty p1 0 [dpA, npA] scA ∧
          LiveLctxEntryMemSafe H dpA fidA := by
      intro ns; induction ns with
      | nil => intro _ _ h; cases h
      | cons nd tl ih =>
        intro q hch hm; cases hch with
        | cons _ hc hent hrest =>
          rcases List.mem_cons.mp hm with rfl | htl; exact ⟨_, _, _, _, hc,
            hent⟩; exact ih hrest htl
    exact go hLctx hp1
  obtain ⟨dpA, npA, scA, fidA, hcPA, hentA⟩ := hEnt0
  have hdpA : dpA = dp0 := by
    rcases hcPA.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hpe, _⟩
    · rcases hcP0.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hpe, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'; cases hp2'; rfl
      · cases hpe
    · cases hpe
  subst hdpA
  rcases hentA with ⟨ipA, fpA, upA, tpA, idxA, unA, tyA, biA, hcDA, hIdxA, hFpA, hUpA, hTpA⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hcDA, _⟩
  · have ⟨hfpA, htpA⟩ : fpA = fp0 ∧ tpA = tp0 := by
      rcases hcDA.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hpe, _⟩
      · rcases hcD0.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hpe, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'
          injection hp2' with hobs _; injection hobs with _ h1; injection h1 with h2 h3
          injection h3 with _ h4; injection h4 with h5 _; exact ⟨h2, h5⟩
        · cases hpe
      · cases hpe
    have hFidA := liveNameIn_func hWf0 hFpA (hfpA ▸ hFp0); subst hFidA
    have hTyA := liveExprIn_func hWf0 hTpA (htpA ▸ hTpBack tyE' hTp1); subst hTyA
    have hscP : scA = scalarToBytes i64 fidA.hash := by
      have hcPA1 := lkTwoZoneCtor_monoOn hle08.to_lkHeapMonoOn hP0 hcPA
      rcases hcPA1.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hpe, _⟩
      · rcases hcP1.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hpe, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'; cases hp2'; rfl
        · cases hpe
      · cases hpe
    exact ⟨p1, dpA, npA, ipA, fpA, upA, tpA, idxA, unA, biA, hp1, hscP ▸ hcPA, hcDA,
      hIdxA, hFpA, hUpA, hTpA⟩
  · exfalso
    rcases hcDA.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩
    · rcases hcD0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩
      · rw [ho1] at ho2; cases ho2; omega
      · cases hpe
    · cases hpe

private theorem fi_c1_slots_prov {H H6 H8 H10 : LkHeapMap} {ext : AllocMap}
    {stRaw envRaw tyP : BitVec 64} {td : LkDecodeTcStateData} {c1' : LkDecodeExprMapData}
    {Rrest6 Rbase : Bag} {fid : LkName}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSub6 : LkHeapLeOn (fun _ => True) H H6)
    (hle68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd c1'.bag Rrest6))) H6 H8)
    (hle810 : LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd ({ td with c1 := c1' }).bag Rbase))) H8 H10)
    (hWf10 : LkHeapWf H10)
    (hProv8 : ∀ s ∈ c1'.slots, s.st = 1#32 →
      (∃ s0 ∈ td.c1.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) ∨
      (s.val = tyP ∧ ∃ kE', LiveExprIn H8 s.key kE' ∧ kE'.eqv (.fvar fid) = true)) :
    ∀ s ∈ ({ td with c1 := c1' }).c1.slots, s.st = 1#32 →
      ∀ fid', LiveExprIn H10 s.key (.fvar fid') →
        (∃ s0 ∈ td.c1.slots, s0.st = 1#32 ∧ LiveExprIn H s0.key (.fvar fid')) ∨ fid' = fid := by
  intro s hs hst fid' hk10
  have ⟨hbk, _⟩ := v2Obs_fb2_bagOfMapSlots_pos hs hst
  dsimp only at hbk
  have hRk8 : HeapReach H8 (rcSupp (bagAdd ({ td with c1 := c1' }).bag Rbase)) s.key :=
    TwoZoneReach.root (by
      simp only [LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, rcSupp, bagAdd]; omega)
  rcases hProv8 s hs hst with ⟨s0, hs0, hst0, hkEq, _⟩ | ⟨_, kE', hk8', hEqv'⟩
  · left
    have hne0 : td.c1.es ≠ 0#64 := fun h0 => by rw [(hTc.2.2.2.2.1.1 h0).2.2.1] at hs0; cases hs0
    obtain ⟨⟨k0, hk0⟩, _⟩ := (hTc.2.2.2.2.1.2 hne0).2.2.2.2.2.2.2.2.2.2 s0 hs0 hst0
    have hk0_6 := liveExprIn_mono_on hSub6 (fun _ _ _ _ => trivial) trivial hk0
    have hRk6 : HeapReach H6 (rcSupp (bagAdd c1'.bag Rrest6)) s0.key :=
      TwoZoneReach.root (by rw [hkEq]; unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)
    have hk0_8 := hkEq ▸ liveExprIn_mono_on hle68 (heapClosed_reach H6 _) hRk6 hk0_6
    have hk0_10 := liveExprIn_mono_on hle810 (heapClosed_reach H8 _) hRk8 hk0_8
    have hEq := liveExprIn_func hWf10 hk0_10 hk10; subst hEq
    exact ⟨s0, hs0, hst0, hk0⟩
  · right
    have hk8_f : LiveExprIn H8 s.key (.fvar fid) := v2Obs_eqv_fvar_eq hEqv' ▸ hk8'
    have hk10_f := liveExprIn_mono_on hle810 (heapClosed_reach H8 _) hRk8 hk8_f
    cases liveExprIn_func hWf10 hk10 hk10_f; rfl

/-! ## 2. `c1` Cache Insert & `lk_tc_infer` `.fvar` Stepper -/

private theorem fi_c1_mem_rebuild {H6 H8 : LkHeapMap} {ext ext8 : AllocMap}
    {rt pool envRaw stRaw tc lh ln lp lps fuel nms : BitVec 64} {ds er pad : BitVec 32}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {c1' : LkDecodeExprMapData}
    {Freg Fout : Mem 64 → Prop} {m8 : Mem 64}
    (hEnv6 : sfSafeEnvInv (H6, ext) envRaw ed)
    (hKeepNonC1 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ q c, ext q = some c → (∀ mF, Fc1 mF → q ∈ mF) → ext8 q = some c)
    (hInC0 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc1 mF → td.c0.es ≠ 0#64 → td.c0.es ∈ mF)
    (hInC2 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc1 mF → td.c2.es ≠ 0#64 → td.c2.es ∈ mF)
    (hInC3 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc1 mF → td.c3.es ≠ 0#64 → td.c3.es ∈ mF)
    (hInC4 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc1 mF → td.c4.es ≠ 0#64 → td.c4.es ∈ mF)
    (hInS0 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc1 mF → td.s0.es ≠ 0#64 → td.s0.es ∈ mF)
    (hInS1 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      ∀ mF, Fc1 mF → td.s1.es ≠ 0#64 → td.s1.es ∈ mF)
    (hm8 :
      let Fc1 : Mem 64 → Prop :=
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
        td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
        td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
        cell64 (stRaw + 208#64) td.envVer ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
        ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
      (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆ c1'.mem (H8, ext8) (stRaw + 64#64) ⋆ Fc1)
        m8) :
    (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      ({ td with c1 := c1' }).mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆
      Freg ⋆ Fout) m8 := by
  let Fc1 : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
    td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
    td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆
    sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
    ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
  have hKeepM : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64},
      (∀ mF, Fc1 mF → d.es ≠ 0#64 → d.es ∈ mF) →
      ∀ {mx}, d.mem (H6, ext) mp mx → d.mem (H8, ext8) mp mx := fun hIn =>
    v2Obs_fb2_map_mem_mono fun c hne hp => hKeepNonC1 _ c hp fun mF hmF => hIn mF hmF hne
  have hKeepP : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64},
      (∀ mF, Fc1 mF → d.es ≠ 0#64 → d.es ∈ mF) →
      ∀ {mx}, d.mem (H6, ext) mp mx → d.mem (H8, ext8) mp mx := fun hIn =>
    v2Obs_fb2_pset_mem_mono fun c hne hp => hKeepNonC1 _ c hp fun mF hmF => hIn mF hmF hne
  have hKeepE : ∀ {mx}, ed.mem (H6, ext) envRaw mx → ed.mem (H8, ext8) envRaw mx :=
    v2Obs_fb2_env_mem_mono fun c hne hp => hKeepNonC1 ed.es c hp fun mF hmF => by
      obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by fperm hmF :
        (ed.mem (H6, ext) envRaw ⋆ _) mF)
      rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv6 hne hmE)
  have h8a := sep_mono (fun _ => hKeepM hInC0)
    (by dsimp only at hm8; fperm hm8 : (td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ _) m8)
  have h8b := sep_mono (fun _ => hKeepM hInC2)
    (by fperm h8a : (td.c2.mem (H6, ext) (stRaw + 88#64) ⋆ _) m8)
  have h8c := sep_mono (fun _ => hKeepM hInC3)
    (by fperm h8b : (td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ _) m8)
  have h8d := sep_mono (fun _ => hKeepM hInC4)
    (by fperm h8c : (td.c4.mem (H6, ext) (stRaw + 136#64) ⋆ _) m8)
  have h8e := sep_mono (fun _ => hKeepP hInS0)
    (by fperm h8d : (td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ _) m8)
  have h8f := sep_mono (fun _ => hKeepP hInS1)
    (by fperm h8e : (td.s1.mem (H6, ext) (stRaw + 184#64) ⋆ _) m8)
  have h8g := sep_mono (fun _ => hKeepE) (by fperm h8f : (ed.mem (H6, ext) envRaw ⋆ _) m8)
  unfold LkDecodeTcStateData.mem; fperm h8g

private theorem fi_infer_c1_insert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k3 : Nat} (hk3 : minFloor + 3 * stepCost ≤ k3) (hmb3 : k3 ≤ maxB)
    {rt pool envRaw stRaw tc e tyP lh ln lp lps fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag} {fid : LkName} {tyE : LkExpr}
    {Freg Fout : Mem 64 → Prop} {m6 : Mem 64} {Q : Post tExpE}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hNoDup : v2ObsLctxNoDup H lctxN)
    (hFvarTy : v2ObsLctxFvarTy H lctxN fid tyE) (hCok : v2ObsTcCachesOk H ed lctxN td)
    (hInv0 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (htyNe : tyP ≠ 0#64) (he : LiveExprIn H e (.fvar fid))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e)
    (htyL6 : LiveExprIn (H.incAtN tyP 1) tyP tyE)
    (hInv6 : v2HeapInv (H.incAtN tyP 1) (rcAdd1 (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R))) tyP))
    (hSub6 : LkHeapLeOn (fun _ => True) H (H.incAtN tyP 1))
    (hm6 : (LkTwoZoneExtInv rt (H.incAtN tyP 1) LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m6)
    (hQ : ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' →
      (∀ q c, ext q = some c → q ≠ td.c1.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed → sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngIdx = td.ngIdx →
      (∀ s ∈ td'.c1.slots, s.st = 1#32 → ∀ fid', LiveExprIn H' s.key (.fvar fid') →
        (∃ s0 ∈ td.c1.slots, s0.st = 1#32 ∧ LiveExprIn H s0.key (.fvar fid')) ∨ fid' = fid) →
      v2ObsTcCachesOk H' ed lctxN td' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel err pad 0#64 0#64 0#64 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel err pad 0#64 0#64 0#64 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((ok = true ∧ r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ tyE.eqv rE = true) ∨
       (ok = false ∧ r = 0#64 ∧ err ≠ 0#32)) →
      Q (ok, r, err, ()) m') :
    cCall1 (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k3)
      "lk_expr_map_insert" t5 i32 (rt, pool, stRaw + 64#64, e, tyP, ())
      (fun ins m8 =>
        if ins = 2#32 then
          mTcFailOom (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
            lkSfAccHookMod.fns) k3) tc (fun ec =>
            cDec (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
              lkSfAccHookMod.fns) k3) rt tyP (scopedRecDepthExit tc
              (fun m'' => Q (false, 0#64, ec, ()) m''))) m8
        else scopedRecDepthExit tc (fun m'' => Q (true, tyP, 0#32, ()) m'') m8) m6 := by
  let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)
  let H6 := H.incAtN tyP 1
  have hle6 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag Rbase))) H H6 :=
    hSub6.anti fun _ _ => trivial
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hDec3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hSetErr3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hMapIns3 := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (v2Obs_fb_lift_mpz_extra 33 rfl)
  have hEnv6 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hSub6.anti fun _ _ => trivial) (fun _ _ _ hp => hp)) hInv6.1.1
  have hTc6 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hSub6.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
  have hCok6 := v2Obs_tcCachesOk_mono hTc hLctx hInv6.1.1 hle6 hCok
  have hLctx6 : LiveLctxChainMemSafe H6 lctxN lh := by
    cases hLctx with
    | nil => exact .nil
    | cons h1 hc he' hr' =>
      exact liveLctxChainMemSafe_mono_on (S := fun _ => True) hSub6 (fun _ _ _ _ => trivial)
        trivial (.cons h1 hc he' hr')
  have hm6' : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H6, ext) stRaw rt pool envRaw ⋆ ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout) m6 := by
    have h0 : (td.mem (H, ext) stRaw rt pool envRaw ⋆
        (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆
         sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
         ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout)) m6 := by fperm hm6
    have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB := H6) (fun _ _ _ _ hp =>
      hp)) h0
    have h1e : (ed.mem (H, ext) envRaw ⋆
        (td.mem (H6, ext) stRaw rt pool envRaw ⋆ LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆
         sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
         Freg ⋆ Fout)) m6 := by fperm h1
    have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB := H6) (fun _ _ hp =>
      hp)) h1e
    fperm h2
  let Rrest6 := bagAdd (v2BagOfOptPtr tyP) (bagAdd (bagSingle td.ngPfx)
    (bagAdd td.c0.bag (bagAdd td.c2.bag (bagAdd td.c3.bag (bagAdd td.c4.bag
      (bagAdd td.s0.bag (bagAdd td.s1.bag Rbase)))))))
  have hBagC1Swap : rcAdd1 (bagAdd td.bag Rbase) tyP = bagAdd td.c1.bag Rrest6 := by
    funext q; simp only [Rrest6, Rbase, LkDecodeTcStateData.bag, rcAdd1, bagAdd, v2BagOfOptPtr,
      htyNe, ↓reduceIte, bagSingle]; split <;> omega
  let Fc1 : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    td.c0.mem (H6, ext) (stRaw + 40#64) ⋆ td.c2.mem (H6, ext) (stRaw + 88#64) ⋆
    td.c3.mem (H6, ext) (stRaw + 112#64) ⋆ td.c4.mem (H6, ext) (stRaw + 136#64) ⋆
    td.s0.mem (H6, ext) (stRaw + 160#64) ⋆ td.s1.mem (H6, ext) (stRaw + 184#64) ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆
    sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
    ed.mem (H6, ext) envRaw ⋆ Freg ⋆ Fout
  have hSplC1 : ∀ q c, ext q = some c → (td.c1.es ≠ 0#64 ∧ q = td.c1.es) ∨
      (∀ mF, Fc1 mF → q ∈ mF) := by
    intro q c hq
    by_cases hqc1 : td.c1.es ≠ 0#64 ∧ q = td.c1.es
    · exact Or.inl hqc1
    · right; intro mF hmF
      rcases hSplit q c hq with ⟨_, hqTc⟩ | hqSt | hqEnv | ⟨hneE, hqEs⟩ | hBuf | hF'
      · rw [hqTc]; exact sep_mem_of_left (by
          unfold Fc1 sfTcMem at hmF; fperm hmF) fun _ => v2Obs_fb2_cell64_mem_base
      · rw [hqSt]; exact sep_mem_of_left (by
          unfold Fc1 at hmF; fperm hmF) fun _ => v2Obs_fb2_cell64_mem_base
      · rw [hqEnv]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc1 at hmF; fperm hmF :
          (ed.mem (H6, ext) envRaw ⋆ _) mF)
        rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (v2Obs_fb2_env_base_in_mem hEnv6 hmE)
      · rw [hqEs]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc1 at hmF; fperm hmF :
          (ed.mem (H6, ext) envRaw ⋆ _) mF)
        rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv6 hneE hmE)
      · have step : ∀ (a : AllocMap) (es : BitVec 64) (tok : Option Nat),
            (if es = 0#64 then a else
              match tok with | some k => AllocMap.insert a es k | none => a) q = some c →
            (es ≠ 0#64 ∧ q = es) ∨ a q = some c := fun _ _ _ h =>
          (v2Obs_fb2_cacheBuf_ins.mp h).imp (fun x => ⟨x.1, x.2.1⟩) And.right
        have hInM : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
            sfSafeExprMapInv (H6, ext) d → (d.mem (H6, ext) mp ⋆ Rx) mF → d.es ≠ 0#64 →
            q = d.es → q ∈ mF := fun hMd hM hne heq => by
          subst heq; obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp hM
          rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_map_es_in_mem hMd hne hmD)
        have hInP : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
            sfSafeExprPsetInv (H6, ext) d → (d.mem (H6, ext) mp ⋆ Rx) mF → d.es ≠ 0#64 →
            q = d.es → q ∈ mF := fun hPd hM hne heq => by
          subst heq; obtain ⟨mD, _, huD, _, hmD, _⟩ := sep_iff.mp hM
          rw [← huD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_pset_es_in_mem hPd hne hmD)
        unfold v2TcCacheBufs at hBuf
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInP hTc6.2.2.2.2.2.2.2.2.2 (by
          unfold Fc1 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInP hTc6.2.2.2.2.2.2.2.2.1 (by
          unfold Fc1 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc6.2.2.2.2.2.2.2.1 (by
          unfold Fc1 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc6.2.2.2.2.2.2.1 (by
          unfold Fc1 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc6.2.2.2.2.2.1 (by
          unfold Fc1 at hmF; fperm hmF) hn heq
        rcases step _ _ _ hBuf with h | hBuf; exact absurd h hqc1
        rcases step _ _ _ hBuf with ⟨hn, heq⟩ | hBuf; exact hInM hTc6.2.2.2.1 (by
          unfold Fc1 at hmF; fperm hmF) hn heq
        simp [AllocMap.empty] at hBuf
      · obtain ⟨mF0, _, huF, _, hmF0, _⟩ := sep_iff.mp (by
          unfold Fc1 at hmF; fperm hmF : (Fout ⋆ _) mF)
        rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hF' mF0 hmF0)
  have heR6 : HeapReach H6 (rcSupp Rrest6) e :=
    heapReach_mono_roots (fun q hq => by simp only [Rrest6, Rbase, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) (hSub6.anti fun _ _ => trivial)
        (fun _ hx => TwoZoneReach.root hx) e heR)
  have htyR6 : HeapReach H6 (rcSupp Rrest6) tyP := TwoZoneReach.root (by
    simp only [Rrest6, rcSupp, bagAdd, v2BagOfOptPtr, htyNe, ↓reduceIte, bagSingle]; omega)
  refine ⟨fun r m8 => ∃ H8 ext8 c1',
      LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd c1'.bag Rrest6))) H6 H8 ∧
      (∀ q c, ext q = some c → q ≠ td.c1.es → ext8 q = some c) ∧
      (∀ q c, ext8 q = some c →
        (c1'.es ≠ 0#64 ∧ q = c1'.es ∧ c1'.tokEs = some c) ∨
        ((td.c1.es ≠ 0#64 → q ≠ td.c1.es) ∧ ext q = some c)) ∧
      sfSafeExprMapInv (H8, ext8) c1' ∧
      v2HeapInv H8 (bagAdd c1'.bag Rrest6) ∧
      (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆ c1'.mem (H8, ext8) (stRaw + 64#64) ⋆
        Fc1) m8 ∧
      (∀ s ∈ c1'.slots, s.st = 1#32 →
        (∃ s0 ∈ td.c1.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) ∨
        (s.val = tyP ∧ ∃ kE', LiveExprIn H8 s.key kE' ∧ kE'.eqv (.fvar fid) = true)),
    hMapIns3 (rt, pool, stRaw + 64#64, e, tyP, ()) m6 _ _
      (v2Obs_fb_mapInsert_v2 (hBagC1Swap ▸ hInv6) hTc6.2.2.2.2.1 hSplC1
        (liveExprIn_mono_on (hSub6.anti fun _ _ => trivial) (heapClosed_reach H _) heR he)
        htyL6 heR6 htyR6
        (by unfold LkDecodeTcStateData.mem at hm6'; dsimp only [Fc1]; fperm hm6')
        fun _ H8 ext8 c1' m8 hle8 hKeep8 hExtNew8 _ hMap8 hInv8 hm8 hProv8 =>
          ⟨H8, ext8, c1', hle8, hKeep8, hExtNew8, hMap8, hInv8, hm8, hProv8⟩), ?_⟩
  rintro ⟨ins, ⟨⟩⟩ m8 ⟨H8, ext8, c1', hle68, hKeep8, hExtNew8, hMap8, hInv8, hm8, hProv8⟩
  let td8 : LkDecodeTcStateData := { td with c1 := c1' }
  have hle68R : LkHeapLeOn (HeapReach H6 (rcSupp Rrest6)) H6 H8 :=
    hle68.anti fun q hq => heapReach_mono_roots (fun x hx => by
      unfold rcSupp at hx ⊢; unfold bagAdd; omega) hq
  have hle08 : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H8 :=
    (hSub6.anti fun _ _ => trivial).trans (hle68R.anti fun q hq =>
      heapReach_mono_roots (fun x hx => by simp only [Rrest6, Rbase, rcSupp, bagAdd] at hx ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) (hSub6.anti fun _ _ => trivial)
          (fun _ hx => TwoZoneReach.root hx) q hq))
  have hKeepNonC1 : ∀ q c, ext q = some c → (∀ mF, Fc1 mF → q ∈ mF) → ext8 q = some c :=
    fun q c hq hInF => by
      by_cases hqc1 : q = td.c1.es
      · subst hqc1
        by_cases h0 : td.c1.es = 0#64
        · exact absurd h0 (fi_ext_some_ne0 (by fperm hm6') hq)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm6'; dsimp only [Fc1]
            fperm hm6' : (td.c1.mem (H6, ext) (stRaw + 64#64) ⋆
              (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆ Fc1)) m6)
          obtain ⟨_, mF, huR, _, _, hmF⟩ := sep_iff.mp hmRest
          have hInC : td.c1.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc6.2.2.2.2.1 h0 hmC
          have hInR : td.c1.es ∈ mRest := by
            rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hInF mF hmF)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
      · exact hKeep8 q c hq hqc1
  have hEnv8 : sfSafeEnvInv (H8, ext8) envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun p => ed.es ≠ 0#64 ∧ p = ed.es) hEnv6
      (lkDecodePreservesOn_of_heapLeOn
        (hle68R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          simp only [Rrest6, Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC1 p c hp fun mF hmF => by
          subst heq; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by unfold Fc1 at hmF; fperm hmF :
            (ed.mem (H6, ext) envRaw ⋆ _) mF)
          rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv6 hne hmE))) hInv8.1.1
  have hMemL : ∀ {A B : Mem 64 → Prop} {q mx}, (A ⋆ B) mx → (∀ mA, A mA → q ∈ mA) → q ∈ mx :=
    fun h hA => let ⟨_, _, hu, _, hmA, _⟩ := sep_iff.mp h
      by rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hA _ hmA)
  have hMemR : ∀ {A B : Mem 64 → Prop} {q mx}, (A ⋆ B) mx → (∀ mB, B mB → q ∈ mB) → q ∈ mx :=
    fun h hB => let ⟨_, _, hu, _, _, hmB⟩ := sep_iff.mp h
      by rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hB _ hmB)
  have hMapPres : ∀ {d : LkDecodeExprMapData},
      sfSafeExprMapInv (H6, ext) d → (∀ q, d.bag q ≤ Rrest6 q) →
      (∀ mF, Fc1 mF → d.es ≠ 0#64 → d.es ∈ mF) → sfSafeExprMapInv (H8, ext8) d :=
    fun {d} hMd hB hIn => sfSafeExprMapInv_preserve (KeepRaw := fun p => d.es ≠ 0#64 ∧ p = d.es) hMd
      (lkDecodePreservesOn_of_heapLeOn
        (hle68R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          have := hB x; unfold rcSupp at hx ⊢; omega) hq)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC1 p c hp fun mF hmF => heq ▸ hIn mF hmF hne))
  have hPsetPres : ∀ {d : LkDecodeExprPsetData},
      sfSafeExprPsetInv (H6, ext) d → (∀ q, d.bag q ≤ Rrest6 q) →
      (∀ mF, Fc1 mF → d.es ≠ 0#64 → d.es ∈ mF) → sfSafeExprPsetInv (H8, ext8) d :=
    fun {d} hPd hB hIn => sfSafeExprPsetInv_preserve (KeepRaw := fun p => d.es ≠ 0#64 ∧
      p = d.es) hPd
      (lkDecodePreservesOn_of_heapLeOn
        (hle68R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          have := hB x; unfold rcSupp at hx ⊢; omega) hq)
        (fun p c ⟨hne, heq⟩ hp => hKeepNonC1 p c hp fun mF hmF => heq ▸ hIn mF hmF hne))
  have hInC0 : ∀ mF, Fc1 mF → td.c0.es ≠ 0#64 → td.c0.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemL h fun _ h => hMemL h fun _ h => hMemR h fun _ hmD =>
          v2Obs_fb2_map_es_in_mem hTc6.2.2.2.1 hne hmD
  have hInC2 : ∀ mF, Fc1 mF → td.c2.es ≠ 0#64 → td.c2.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemL h fun _ h => hMemR h fun _ hmD => v2Obs_fb2_map_es_in_mem hTc6.2.2.2.2.2.1 hne hmD
  have hInC3 : ∀ mF, Fc1 mF → td.c3.es ≠ 0#64 → td.c3.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_map_es_in_mem hTc6.2.2.2.2.2.2.1 hne hmD
  have hInC4 : ∀ mF, Fc1 mF → td.c4.es ≠ 0#64 → td.c4.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_map_es_in_mem hTc6.2.2.2.2.2.2.2.1 hne hmD
  have hInS0 : ∀ mF, Fc1 mF → td.s0.es ≠ 0#64 → td.s0.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h => hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_pset_es_in_mem hTc6.2.2.2.2.2.2.2.2.1 hne hmD
  have hInS1 : ∀ mF, Fc1 mF → td.s1.es ≠ 0#64 → td.s1.es ∈ mF := fun _ hmF hne =>
    hMemL hmF fun _ h => hMemL h fun _ h => hMemL h fun _ h => hMemL h fun _ h =>
      hMemL h fun _ h =>
        hMemR h fun _ hmD => v2Obs_fb2_pset_es_in_mem hTc6.2.2.2.2.2.2.2.2.2 hne hmD
  have hTc8 : sfSafeTcInv (H8, ext8) stRaw envRaw td8 :=
    ⟨hTc6.1, hTc6.2.1,
     (let ⟨nmV, hnmV⟩ := hTc6.2.2.1
      ⟨nmV, lkDecodeDenNz_mono_on (p := td.ngPfx) hle68R (heapClosed_reach H6 _)
        (TwoZoneReach.root (by
          simp only [Rrest6, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hnmV⟩),
     hMapPres (d := td.c0) hTc6.2.2.2.1 (fun q => by simp only [Rrest6, bagAdd]; omega) hInC0,
     hMap8,
     hMapPres (d := td.c2) hTc6.2.2.2.2.2.1 (fun q => by simp only [Rrest6, bagAdd]; omega) hInC2,
     hMapPres (d := td.c3) hTc6.2.2.2.2.2.2.1 (fun q => by simp only [Rrest6, bagAdd]; omega) hInC3,
     hMapPres (d := td.c4) hTc6.2.2.2.2.2.2.2.1 (fun q => by
       simp only [Rrest6, bagAdd]; omega) hInC4,
     hPsetPres (d := td.s0) hTc6.2.2.2.2.2.2.2.2.1 (fun q => by
       simp only [Rrest6, bagAdd]; omega) hInS0,
     hPsetPres (d := td.s1) hTc6.2.2.2.2.2.2.2.2.2 (fun q => by
       simp only [Rrest6, bagAdd]; omega) hInS1⟩
  have hDisjC1 : c1'.es ≠ 0#64 →
      (td.c0.es ≠ 0#64 → c1'.es ≠ td.c0.es) ∧ (td.c2.es ≠ 0#64 → c1'.es ≠ td.c2.es) ∧
      (td.c3.es ≠ 0#64 → c1'.es ≠ td.c3.es) ∧ (td.c4.es ≠ 0#64 → c1'.es ≠ td.c4.es) ∧
      (td.s0.es ≠ 0#64 → c1'.es ≠ td.s0.es) ∧ (td.s1.es ≠ 0#64 → c1'.es ≠ td.s1.es) := by
    intro hne1
    obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by fperm hm8 :
      (c1'.mem (H8, ext8) (stRaw + 64#64) ⋆ (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
        Fc1)) m8)
    have hInC : c1'.es ∈ mC := v2Obs_fb2_map_es_in_mem hMap8 hne1 hmC
    obtain ⟨_, mF, huR, _, _, hmF⟩ := sep_iff.mp hmRest
    have hNe : ∀ {es : BitVec 64}, (∀ mX, Fc1 mX → es ≠ 0#64 → es ∈ mX) → es ≠ 0#64 →
        c1'.es ≠ es := fun hIn hne heq => by
      have hInR : c1'.es ∈ mRest := by
        rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
        rw [heq]; exact hIn mF hmF hne
      exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
        (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
    exact ⟨hNe hInC0, hNe hInC2, hNe hInC3, hNe hInC4, hNe hInS0, hNe hInS1⟩
  have hSplit8 : v2ExtFramedSplit ext8 tc stRaw envRaw ed td8 Fout := fun q c hq => by
    rcases hExtNew8 q c hq with hc1 | ⟨hne1, hq0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fi_cacheBuf_upd_c1 hDisjC1 (Or.inl hc1))))))
    · rcases hSplit q c hq0 with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fi_cacheBuf_upd_c1 hDisjC1 (Or.inr ⟨hne1,
          h5⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp Rbase) lh := fun hne => by
    cases hLctx with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [Rbase, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
        simp only [bagSingle, ↓reduceIte]; omega)
  have hCok8 : v2ObsTcCachesOk H8 ed lctxN td8 := by
    have hCok6_noC1 : v2ObsTcCachesOk H8 ed lctxN { td with c1 := LkDecodeExprMapData.empty } :=
      v2Obs_tcCachesOk_mono (envRaw := envRaw) (stRaw := stRaw) (R := bagAdd (v2BagOfOptPtr tyP) R)
        ⟨hTc6.1, hTc6.2.1, hTc6.2.2.1, hTc6.2.2.2.1,
         ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩,
         hTc6.2.2.2.2.2.1, hTc6.2.2.2.2.2.2.1, hTc6.2.2.2.2.2.2.2.1,
         hTc6.2.2.2.2.2.2.2.2.1, hTc6.2.2.2.2.2.2.2.2.2⟩
        hLctx6 hInv8.1.1 (hle68R.anti fun q hq => heapReach_mono_roots (fun x hx => by
          simp only [Rrest6, Rbase, LkDecodeTcStateData.bag, LkDecodeExprMapData.bag,
            LkDecodeExprMapData.empty, bagOfExprMapSlots, bagEmpty, rcSupp,
              bagAdd] at hx ⊢; omega) hq)
        ⟨hCok6.1, hCok6.2.1, fun _ hs => nomatch hs⟩
    refine ⟨hCok6_noC1.1, hCok6_noC1.2.1, fun s hs hst fid' tyE' hk8 hTy8 => ?_⟩
    rcases hProv8 s hs hst with ⟨s0, hs0, hst0, hkEq, hvEq⟩ | ⟨hvEq, kE', hk8', hEqv'⟩
    · have hne6 : td.c1.es ≠ 0#64 := fun h0 => by rw [(hTc6.2.2.2.2.1.1 h0).2.2.1] at hs0; cases hs0
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hTc6.2.2.2.2.1.2 hne6).2.2.2.2.2.2.2.2.2.2 s0 hs0 hst0
      have ⟨hbk, hbv⟩ := v2Obs_fb2_bagOfMapSlots_pos hs hst
      dsimp only [td8] at hbk hbv
      have hRk : HeapReach H6 (rcSupp (bagAdd c1'.bag Rrest6)) s0.key :=
        TwoZoneReach.root (by rw [hkEq]; unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)
      have hRv : HeapReach H6 (rcSupp (bagAdd c1'.bag Rrest6)) s0.val :=
        TwoZoneReach.root (by rw [hvEq]; unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)
      have hkEqE := liveExprIn_func hInv8.1.1
        (liveExprIn_mono_on hle68 (heapClosed_reach H6 _) hRk hk0) (hkEq ▸ hk8)
      subst hkEqE
      have hTy0 := fi_lctxFvarTy_back hle08 hInv0.1.1 hInv8.1.1 hLctx hLhR0 hTy8
      have hTy6 : v2ObsLctxFvarTy H6 lctxN fid' tyE' := by
        obtain ⟨q, dq, nq, iq, fq, uq, tq, idxq, unq, biq, hqM, hcPq, hcDq, hIdxq, hFpq, hUpq,
          hTpq⟩ := hTy0
        exact ⟨q, dq, nq, iq, fq, uq, tq, idxq, unq, biq, hqM,
          lkTwoZoneCtor_monoOn hSub6.to_lkHeapMonoOn trivial hcPq,
          lkTwoZoneCtor_monoOn hSub6.to_lkHeapMonoOn trivial hcDq,
          liveNatIn_mono_on hSub6 trivial hIdxq,
          liveNameIn_mono_on hSub6 (fun _ _ _ _ => trivial) trivial hFpq,
          liveNameIn_mono_on hSub6 (fun _ _ _ _ => trivial) trivial hUpq,
          liveExprIn_mono_on hSub6 (fun _ _ _ _ => trivial) trivial hTpq⟩
      obtain ⟨vE, hv6, hEqv⟩ := hCok6.2.2 s0 hs0 hst0 fid' tyE' hk0 hTy6
      exact ⟨vE, hvEq ▸ liveExprIn_mono_on hle68 (heapClosed_reach H6 _) hRv hv6, hEqv⟩
    · subst hvEq
      have hEqK := liveExprIn_func hInv8.1.1 hk8 hk8'; subst hEqK
      cases v2Obs_eqv_fvar_eq hEqv'
      have hTyEq : tyE' = tyE :=
        fi_lctxFvarTy_unique hle08 hInv0.1.1 hInv8.1.1 hLctx hLhR0 hNoDup hFvarTy hTy8
      subst hTyEq
      exact ⟨tyE', liveExprIn_mono_on hle68R (heapClosed_reach H6 _) htyR6 htyL6,
        v2Obs_eqv_refl tyE'⟩
  have hm8Full := fi_c1_mem_rebuild hEnv6 hKeepNonC1 hInC0 hInC2 hInC3 hInC4 hInS0 hInS1 hm8
  have hFr8 : ∀ {rdX : BitVec 64} {erX : BitVec 32}, LkExtFramed ext8
      (sfTcMem tc stRaw lh ln lp ds er lps rdX 64#64 fuel erX pad 0#64 0#64 0#64 0#64 nms ⋆
       td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) :=
    fun {rdX erX} => fi_extFramed_of_split_tc hEnv8 hSplit8
  have hInv0z : bagAdd (v2BagOfOptPtr 0#64) (bagAdd td8.bag Rbase) = bagAdd td8.bag Rbase := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hBag8 : bagAdd c1'.bag Rrest6 = bagAdd (v2BagOfOptPtr tyP) (bagAdd td8.bag Rbase) := by
    funext q; simp only [Rrest6, Rbase, td8, LkDecodeTcStateData.bag, bagAdd]; omega
  have hLctx8 : LiveLctxChainMemSafe H8 lctxN lh := by
    cases hLctx with
    | nil => exact .nil
    | cons hnot hc hent hrest =>
      exact liveLctxChainMemSafe_mono_on hle08 (heapClosed_reach H _)
        (hLhR0 fun h => by subst h; exact absurd hc.2.1 (by decide)) (.cons hnot hc hent hrest)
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
    have hBag8d : bagAdd c1'.bag Rrest6 = rcAdd1 (bagAdd td8.bag Rbase) tyP := by
      funext q; simp only [Rrest6, Rbase, td8, LkDecodeTcStateData.bag, rcAdd1, bagAdd,
        v2BagOfOptPtr,
        htyNe, ↓reduceIte, bagSingle]; split <;> omega
    refine ⟨fun _ m10 => ∃ H10,
        LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd td8.bag Rbase))) H8 H10 ∧
        v2HeapInv H10 (bagAdd td8.bag Rbase) ∧
        (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
          sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 fuel 15#32 pad 0#64 0#64 0#64 0#64 nms ⋆
          td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ ed.mem (H8, ext8) envRaw ⋆ Freg ⋆ Fout) m10,
      hDec3 (rt, tyP, ()) m9 _ _ (v2HeapInv_dec hFr8 (hBag8d ▸ hInv8) (by fperm hm9)
        fun _ H10 m10 hle10 _ hInv10 hm10 => ⟨H10, hle10, hInv10, by fperm hm10⟩), ?_⟩
    rintro _ m10 ⟨H10, hle810, hInv10, hm10⟩
    refine ⟨1#64, _, by unfold sfTcMem at hm10; fperm hm10, fun m11 hm11 => ?_⟩
    dsimp only at hm11; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm11
    have hle010 := lkHeapLeOn_reach_trans hle08 (hle810.anti fun q hq =>
      heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
    have hEnv10 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv8
      (lkDecodePreservesOn_of_heapLeOn (hle810.anti fun q hq =>
        heapReach_mono_roots (fun x hx => by simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (fun _ _ _ hp => hp)) hInv10.1.1
    have hTc10 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc8
      (lkDecodePreservesOn_of_heapLeOn (hle810.anti fun q hq =>
        heapReach_mono_roots (fun x hx => by simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (fun _ _ _ hp => hp))
    have hCok10 := v2Obs_tcCachesOk_mono hTc8 hLctx8 hInv10.1.1 hle810 hCok8
    have hC1P10 := fi_c1_slots_prov hTc hSub6 hle68 hle810 hInv10.1.1 hProv8
    exact hQ false 0#64 15#32 H10 ext8 td8 m11 hle010 hKeep8 hSplit8 hEnv10 hTc10 rfl hC1P10 hCok10
      (hInv0z.symm ▸ hInv10)
      (fun q c hq mx hmx => hFr8 q c hq mx (by
        have h1 := fi_tc_env_mem_swap (HA := H10) (HB := H8) (by fperm hmx); fperm h1))
      (by have h1 := fi_tc_env_mem_swap (HA := H8) (HB := H10) (td := td8) (ed := ed)
            (by fperm hm11)
          unfold sfTcMem; fperm h1)
      (Or.inr ⟨rfl, rfl, by decide⟩)
  · rw [ite_eq_right hins2]
    refine ⟨1#64, _, by unfold sfTcMem at hm8Full; fperm hm8Full, fun m9 hm9 => ?_⟩
    dsimp only at hm9; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm9
    have hC1P8 := fi_c1_slots_prov (Rbase := Rbase) hTc hSub6 hle68 (LkHeapLeOn.refl _ H8)
      hInv8.1.1 hProv8
    exact hQ true tyP 0#32 H8 ext8 td8 m9 hle08 hKeep8 hSplit8 hEnv8 hTc8 rfl hC1P8 hCok8
      (hBag8 ▸ hInv8) hFr8 (by unfold sfTcMem; fperm hm9)
      (Or.inl ⟨rfl, htyNe, rfl, tyE, liveExprIn_mono_on hle68R (heapClosed_reach H6 _) htyR6 htyL6,
        v2Obs_eqv_refl tyE⟩)

public section

/-- Compiled `lk_tc_infer` on a live `.fvar fid` in `lctxN` (also tracking `c1` key provenance!). -/
theorem v2Obs_fi_lkTcInfer_fvar {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 8 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt pool envRaw stRaw tc e lh ln lp lps fuel nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag} {fid : LkName} {tyE : LkExpr}
    {Freg Fout : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hNoDup : v2ObsLctxNoDup H lctxN)
    (hFvarTy : v2ObsLctxFvarTy H lctxN fid tyE) (hCok : v2ObsTcCachesOk H ed lctxN td)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hSplit : v2ExtFramedSplit ext tc stRaw envRaw ed td Fout)
    (hFr : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout))
    (htc8 : tc + 8#64 ≠ 0#64) (hfuel : 1 ≤ fuel.toNat)
    (he : LiveExprIn H e (.fvar fid))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Freg ⋆ Fout) m)
    (hQ : ∀ (r : BitVec 64) (err : BitVec 32) (fuel' : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) H H' →
      (∀ q c, ext q = some c → q ≠ td.c1.es → ext' q = some c) →
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout →
      sfSafeEnvInv (H', ext') envRaw ed → sfSafeTcInv (H', ext') stRaw envRaw td' →
      td'.ngIdx = td.ngIdx →
      (∀ s ∈ td'.c1.slots, s.st = 1#32 → ∀ fid', LiveExprIn H' s.key (.fvar fid') →
        (∃ s0 ∈ td.c1.slots, s0.st = 1#32 ∧ LiveExprIn H s0.key (.fvar fid')) ∨ fid' = fid) →
      v2ObsTcCachesOk H' ed lctxN td' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ Freg ⋆ Fout) m' →
      ((r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ tyE.eqv rE = true) ∨
       (r = 0#64 ∧ err ≠ 0#32)) →
      Q (r, ()) m') :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_infer" t2 [i64] (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)
  let Rall := bagAdd td.bag Rbase
  let F : Mem 64 → Prop := Freg ⋆ Fout
  have hMemLk : lk_tc_infer ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_infer ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemCore : lean__tc_infer_type_core ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemFvar : lean__tc_infer_fvar ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  let k1 := k - stepCost; let k2 := k1 - stepCost; let k3 := k2 - stepCost; let k4 := k3 - stepCost
  have hk4 : minFloor + 3 * stepCost ≤ k4 := by omega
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
  have hInc3 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k3) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hFindFv4 := v2Obs_fb_lift_ext api ro hk4 (by omega)
    (by decide) (by decide) (by decide) (v2Obs_fb_lift_lower_extra 28 rfl)
  have hGet4 := v2Obs_fb_lift_ext api ro hk4 (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has)
  have hInc4 := v2Obs_fb_lift_ext api ro hk4 (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have heRall : HeapReach H (rcSupp Rall) e :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR
  have hInv0 : bagAdd (v2BagOfOptPtr 0#64) Rall = Rall := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hInvInc : ∀ {p : BitVec 64}, p ≠ 0#64 → rcAdd1 Rall p = bagAdd (v2BagOfOptPtr p) Rall :=
    fun {p} hp => by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hp, ↓reduceIte,
        bagSingle]; split <;> omega
  let Ppost : Post tExpE := fun (ok, r, err, ()) m' =>
    ∃ fuel' H' ext' td',
      LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' ∧
      (∀ q c, ext q = some c → q ≠ td.c1.es → ext' q = some c) ∧
      v2ExtFramedSplit ext' tc stRaw envRaw ed td' Fout ∧
      sfSafeEnvInv (H', ext') envRaw ed ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
      td'.ngIdx = td.ngIdx ∧
      (∀ s ∈ td'.c1.slots, s.st = 1#32 → ∀ fid', LiveExprIn H' s.key (.fvar fid') →
        (∃ s0 ∈ td.c1.slots, s0.st = 1#32 ∧ LiveExprIn H s0.key (.fvar fid')) ∨ fid' = fid) ∧
      v2ObsTcCachesOk H' ed lctxN td' ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag Rbase)) ∧
      LkExtFramed ext'
        (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel' err pad 0#64 0#64 0#64 0#64 nms ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F) m' ∧
      ((ok = true ∧ r ≠ 0#64 ∧ err = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ tyE.eqv rE = true) ∨
       (ok = false ∧ r = 0#64 ∧ err ≠ 0#32))
  have hFuelNe0 : fuel ≠ 0#64 := fun h0 => by rw [h0] at hfuel; simp at hfuel
  refine api.step (k := k) hMemLk (by omega) (by omega) hmb ?_
  refine lk_tc_infer_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Q _ ?_
  refine ⟨stRaw, _, by unfold sfTcMem at hm; fperm hm, rt, _,
    by unfold LkDecodeTcStateData.mem at hm; fperm hm, Ppost, ?_, ?_⟩
  · refine api.step (k := k1) hMemLean (by omega) (by omega) (by omega) ?_
    refine lean__tc_infer_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Ppost _ ?_
    refine ⟨Ppost, api.step (k := k2) hMemCore (by omega) (by omega) (by omega) ?_, fun _ _ h => h⟩
    refine lean__tc_infer_type_core_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Ppost _ ?_
    have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
    obtain ⟨hdrE, RE, hmHdrE⟩ := v2_liveExpr_objDataAt hLh0 he
    refine ⟨fun r m1 => r.1 = 0#32 ∧ m = m1,
      hHlb3 (e, ()) m _ _ (by
        dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
        exact ⟨hdrE, (LkExpr.fvar fid).data, RE, hmHdrE, by
          simp [LkExpr.data, Core.ProofsData.lkDataLooseBVarRange_mkData]⟩), ?_⟩
    rintro ⟨hlb, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
    refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm; fperm hm, ?_⟩
    dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
    refine ⟨0#64, 64#64, fuel, _, by unfold sfTcMem at hm; fperm hm, ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right hFuelNe0]
    intro m2 hm2
    have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64 0#64
          nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m2 := by
      unfold sfTcMem; fperm hm2
    refine ⟨fun () m3 => m2 = m3,
      hSync3 (tc, ()) m2 _ _ (v2Obs_fb2_syncEnv_noop hEnv hVer (by fperm hm2') rfl), ?_⟩
    rintro ⟨⟩ m3 rfl
    refine ⟨stRaw, _, by unfold sfTcMem at hm2'; fperm hm2', pool, _,
      by unfold LkDecodeTcStateData.mem at hm2'; fperm hm2', ?_⟩
    dsimp only [leanTcInferCoreCache]; simp only [↓reduceIte]
    have hBagC1 : ∀ p, td.c1.bag p ≤ Rall p := fun p => by
      dsimp only [Rall, LkDecodeTcStateData.bag]; unfold bagAdd; omega
    refine ⟨fun r m4 => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64 0#64
          nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m4 ∧
        (r.1 = 0#64 ∨ r.1 = 2#64 ∨ ∃ s ∈ td.c1.slots, s.st = 1#32 ∧ s.val = r.1 ∧
          ∃ kE, LiveExprIn H s.key kE ∧ kE.eqv (.fvar fid) = true),
      hMapFind3 (rt, pool, stRaw + 64#64, e, ()) m2 _ _ (v2Obs_fb_mapFind_v2 hInv hTc.2.2.2.2.1
        hBagC1 he heRall (by unfold LkDecodeTcStateData.mem at hm2'; fperm hm2')
        fun hit m4 hm4 hhit => ⟨by unfold LkDecodeTcStateData.mem; fperm hm4, hhit⟩), ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m4 ⟨hm4, hhit⟩
    have hInvSwap0 : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd ed.bag R)) := by
      funext q; simp only [bagAdd]; omega
    rcases hhit with rfl | rfl | ⟨s, hs, hst, rfl, kE, hkL, hkEqv⟩
    · rw [ite_eq_right (by decide), ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl)]
      have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv.1.2.2.2.2.2.1
      refine ⟨fun r m5 => r.1 = 1#32 ∧ m4 = m5,
        hTag3 (e, ()) m4 _ _ (liveExprIn_lkObjTagSpec hLh4 he ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
      refine ⟨fun (okF, tyP, errF, ()) m6 => okF = true ∧ errF = 0#32 ∧ tyP ≠ 0#64 ∧
          LkHeapLeOn (fun _ => True) H (H.incAtN tyP 1) ∧
          LiveExprIn (H.incAtN tyP 1) tyP tyE ∧ v2HeapInv (H.incAtN tyP 1) (rcAdd1 Rall tyP) ∧
          (LkTwoZoneExtInv rt (H.incAtN tyP 1) LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
              0#64 nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m6, ?_, ?_⟩
      · refine api.step (k := k3) hMemFvar (by omega) (by omega) (by omega) ?_
        refine lean__tc_infer_fvar_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m4 _ _ ?_
        refine ⟨fun r m5 => m4 = m5 ∧ r.1 ≠ 0#64 ∧ ∃ tyP,
            (∃ R', (cell64 (r.1 + 32#64) tyP ⋆ R') m4) ∧ LiveExprIn H tyP tyE ∧
            HeapReach H (rcSupp Rall) tyP,
          hFindFv4 (tc + 8#64, e, ()) m4 _ _ (v2Obs_fb2_lctxFindDeclFvar_ty htc8 hLh4
            (hInvSwap0 ▸ hInv) hLctx hNoDup hFvarTy ⟨_, by unfold sfTcMem at hm4; fperm hm4⟩
            he (hInvSwap0 ▸ heRall)
            fun d ip fp up tyP scD hdNe hcD htyL htyR0 => by
              obtain ⟨_, _, _, _, _, hmD⟩ := liveCtor_sep hLh4 hcD
              rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
                BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                BitVec.add_assoc, show (16#64 : BitVec 64) + 8 = 24#64 by decide,
                BitVec.add_assoc, show (24#64 : BitVec 64) + 8 = 32#64 by decide] at hmD
              exact ⟨rfl, hdNe, tyP, ⟨_, by fperm hmD⟩, htyL, by
                dsimp only [Rall, Rbase]; exact hInvSwap0.symm ▸ htyR0⟩), ?_⟩
        rintro ⟨d, ⟨⟩⟩ m5 ⟨rfl, hdNe, tyP, ⟨Rcell, hmCell⟩, htyL, htyRall⟩
        rw [ite_eq_right hdNe]
        refine ⟨fun r m6 => tyP = r.1 ∧ m4 = m6,
          hGet4 (d, 3#32, ()) m4 _ _ ⟨tyP, Rcell, by
            rw [BitVec.add_assoc, show (8#64 : BitVec 64) + (3#32).setWidth 64 <<< 3 = 32#64 by
              decide]
            exact hmCell, ⟨rfl, rfl⟩⟩, ?_⟩
        rintro ⟨ty, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
        have htyNe : tyP ≠ 0#64 := liveExprIn_ne_zero htyL
        refine ⟨fun () m7 => LkHeapLeOn (fun _ => True) H (H.incAtN tyP 1) ∧
            v2HeapInv (H.incAtN tyP 1) (rcAdd1 Rall tyP) ∧
            (LkTwoZoneExtInv rt (H.incAtN tyP 1) LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
                0#64 nms ⋆
              td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m7,
          hInc4 (tyP, ()) m4 _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH htyL)
            (Or.inr (Or.inr htyRall)) (by fperm hm4) fun m7 hSub7 hInv7 hm7 =>
              ⟨hSub7, hInv7, by fperm hm7⟩), ?_⟩
        rintro ⟨⟩ m7 ⟨hSub7, hInv7, hm7⟩
        exact ⟨rfl, rfl, htyNe, hSub7,
          liveExprIn_mono_on (hSub7.anti fun _ _ => trivial) (heapClosed_reach H _) htyRall htyL,
          hInv7, hm7⟩
      · rintro ⟨okF, tyP, errF, ⟨⟩⟩ m6 ⟨rfl, rfl, htyNe, hSub6, htyL6, hInv6, hm6⟩
        simp only [Bool.true_eq_false, ↓reduceIte]
        refine ⟨fun _ m7 => m6 = m7, hDec3 (rt, 1#64, ()) m6 _ _
          (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
        rintro _ m7 rfl
        exact fi_infer_c1_insert api ro (by omega) (by omega) hEnv hTc hLctx hNoDup hFvarTy hCok
          hInv hSplit htyNe he heR htyL6 hInv6 hSub6 (by unfold F at hm6; fperm hm6)
          fun ok r err H' ext' td' m' h1 h2 h3 h4 h5 h6 hc1p h7 h8 h9 h10 h11 =>
            ⟨fuel - 1#64, H', ext', td', h1, h2, h3, h4, h5, h6, hc1p, h7, h8,
             fun q c hq mx hmx => h9 q c hq mx (by unfold F at hmx; fperm hmx),
             by unfold F; fperm h10, h11⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine ⟨fun () m5 =>
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 (fuel - 1#64) 15#32 pad 0#64 0#64 0#64
              0#64 nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m5,
        hSetErr3 (tc, 15#32, 0#64, 0#64, 0#64, ()) m4 _ _ (v2Obs_fb2_setErr_zero (by fperm hm4)
          fun m5 hm5 => by fperm hm5), ?_⟩
      rintro ⟨⟩ m5 hm5
      refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm5; fperm hm5, ?_⟩
      dsimp only; rw [ite_eq_left (by decide)]
      refine ⟨1#64, _, by unfold sfTcMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
      dsimp only at hm6; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm6
      exact ⟨fuel - 1#64, H, ext, td, LkHeapLeOn.refl _ H, fun _ _ h _ => h, hSplit, hEnv, hTc,
        rfl, fun s hs hst _ hk => Or.inl ⟨s, hs, hst, hk⟩, hCok, hInv0.symm ▸ hInv,
        fun q c hq mx hmx => fi_extFramed_of_split_tc hEnv hSplit q c hq mx (by
          unfold F at hmx; fperm hmx),
        by unfold sfTcMem; fperm hm6, Or.inr ⟨rfl, rfl, by decide⟩⟩
    · have hneC1 : td.c1.es ≠ 0#64 := fun h0 => by rw [(hTc.2.2.2.2.1.1 h0).2.2.1] at hs; cases hs
      obtain ⟨_, ⟨vE0, hv0⟩⟩ := (hTc.2.2.2.2.1.2 hneC1).2.2.2.2.2.2.2.2.2.2 s hs hst
      have hHitNe0 : s.val ≠ 0#64 := liveExprIn_ne_zero hv0
      have hHitNe2 : s.val ≠ 2#64 := v2Obs_fb2_liveExpr_ne_two hLh0 hv0
      rw [ite_eq_right hHitNe2, ite_eq_left hHitNe0]
      have hkEq : kE = .fvar fid := v2Obs_eqv_fvar_eq hkEqv; subst hkEq
      obtain ⟨vE, hvL, hvEqv⟩ := hCok.2.2 s hs hst fid tyE hkL hFvarTy
      have hvR : HeapReach H (rcSupp Rall) s.val := TwoZoneReach.root (by
        have hpos := (v2Obs_fb2_bagOfMapSlots_pos hs hst).2
        have hle := hBagC1 s.val; unfold LkDecodeExprMapData.bag at hle; unfold rcSupp; omega)
      refine ⟨fun () m5 => LkHeapLeOn (fun _ => True) H (H.incAtN s.val 1) ∧
          v2HeapInv (H.incAtN s.val 1) (rcAdd1 Rall s.val) ∧
          (LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps 1#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
              0#64 nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m5,
        hInc3 (s.val, ()) m4 _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH hvL)
          (Or.inr (Or.inr hvR)) (by fperm hm4) fun m5 hSub5 hInv5 hm5 =>
            ⟨hSub5, hInv5, by fperm hm5⟩), ?_⟩
      rintro ⟨⟩ m5 ⟨hSub5, hInv5, hm5⟩
      refine ⟨1#64, _, by unfold sfTcMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
      dsimp only at hm6; rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide] at hm6
      have hEnv5 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn (hSub5.anti fun _ _ => trivial) (fun _ _ _ hp =>
          hp)) hInv5.1.1
      have hTc5 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
        (lkDecodePreservesOn_of_heapLeOn (hSub5.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
      have hCok5 := v2Obs_tcCachesOk_mono (R := R) hTc hLctx hInv5.1.1
        (hSub5.anti fun _ _ => trivial) hCok
      exact ⟨fuel - 1#64, H.incAtN s.val 1, ext, td, hSub5.anti fun _ _ => trivial,
        fun _ _ h _ => h, hSplit, hEnv5, hTc5, rfl,
        fun s' hs' hst' fid' hk' => by
          left
          have hne0 : td.c1.es ≠ 0#64 := fun h0 => by
            rw [(hTc.2.2.2.2.1.1 h0).2.2.1] at hs'; cases hs'
          obtain ⟨⟨k0, hk0⟩, _⟩ := (hTc.2.2.2.2.1.2 hne0).2.2.2.2.2.2.2.2.2.2 s' hs' hst'
          have hEq := liveExprIn_func hInv5.1.1
            (liveExprIn_mono_on hSub5 (fun _ _ _ _ => trivial) trivial hk0) hk'
          subst hEq; exact ⟨s', hs', hst', hk0⟩,
        hCok5, hInvInc hHitNe0 ▸ hInv5,
        fun q c hq mx hmx => v2Obs_cell64_dom_eq (tc + 64#64) fuel (fuel - 1#64)
          (F := cell64 tc stRaw ⋆ sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
            cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
            cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 64#64 ⋆
            sfKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
            cell64 (tc + 104#64) 0#64 ⋆ cell64 (tc + 112#64) nms ⋆
            td.mem (H.incAtN s.val 1, ext) stRaw rt pool envRaw ⋆
            ed.mem (H.incAtN s.val 1, ext) envRaw ⋆ F) mx
          (by unfold sfTcMem at hmx; fperm hmx) fun m0 hm0 => hFr q c hq m0 (by
            have h0 : (td.mem (H.incAtN s.val 1, ext) stRaw rt pool envRaw ⋆
                (sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64
                  nms ⋆
                 ed.mem (H.incAtN s.val 1, ext) envRaw ⋆ F)) m0 := by unfold sfTcMem; fperm hm0
            have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H.incAtN s.val 1) (HB :=
              H) (fun _ _ _ _ hp => hp)) h0
            have h1e : (ed.mem (H.incAtN s.val 1, ext) envRaw ⋆
                (td.mem (H, ext) stRaw rt pool envRaw ⋆
                 sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 fuel 0#32 pad 0#64 0#64 0#64 0#64
                   nms ⋆ F)) m0 := by fperm h1
            have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H.incAtN s.val 1) (HB :=
              H) (fun _ _ hp => hp)) h1e
            fperm h2),
        by have h0 : (td.mem (H, ext) stRaw rt pool envRaw ⋆
               (LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
                sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
                  0#64 nms ⋆
                ed.mem (H, ext) envRaw ⋆ F)) m6 := by unfold sfTcMem; fperm hm6
           have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB :=
             H.incAtN s.val 1) (fun _ _ _ _ hp => hp)) h0
           have h1e : (ed.mem (H, ext) envRaw ⋆
               (td.mem (H.incAtN s.val 1, ext) stRaw rt pool envRaw ⋆
                LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
                sfTcMem tc stRaw lh ln lp ds er lps 0#64 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
                  0#64 nms ⋆ F)) m6 := by fperm h1
           have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB :=
             H.incAtN s.val 1) (fun _ _ hp => hp)) h1e
           fperm h2,
        Or.inl ⟨rfl, hHitNe0, rfl, vE,
          liveExprIn_mono_on (hSub5.anti fun _ _ => trivial) (heapClosed_reach H _) hvR hvL, hvEqv⟩⟩
  · rintro ⟨ok, r, err, ⟨⟩⟩ m' ⟨fuel', H', ext', td', hle', hKeep', hSpl', hEnv', hTc', hNg', hc1p',
      hCok', hInv', hFr', hm', hRes⟩
    rcases hRes with ⟨rfl, hrNe, rfl, rE, hrL, hEqv⟩ | ⟨rfl, rfl, herrNe⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m'' => m' = m'', hDec1 (rt, 1#64, ()) m' _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m'' rfl
      exact hQ r 0#32 fuel' H' ext' td' m' hle' hKeep' hSpl' hEnv' hTc' hNg' hc1p' hCok' hInv'
        (fun q c hq mx hmx => hFr' q c hq mx (by unfold F; fperm hmx))
        (by unfold F at hm'; fperm hm') (Or.inl ⟨hrNe, rfl, rE, hrL, hEqv⟩)
    · simp only [↓reduceIte]
      refine ⟨err, _, by unfold sfTcMem sfKernelDiagMem at hm'; fperm hm', ?_⟩
      dsimp only; rw [ite_eq_right (fun h => herrNe h.1)]
      exact hQ 0#64 err fuel' H' ext' td' m' hle' hKeep' hSpl' hEnv' hTc' hNg' hc1p' hCok' hInv'
        (fun q c hq mx hmx => hFr' q c hq mx (by unfold F; fperm hmx))
        (by unfold F at hm'; fperm hm') (Or.inr ⟨rfl, herrNe⟩)

end

/-! ## 3. Public Export: `v2Obs_inferFvar_of_canon` -/

public section

/-- **Compiled `.fvar`-Infer Discharge (`v2Obs_inferFvar_of_canon`):**
unconditionally discharges `v2ObsInferFvarSpec rt pool` on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for every live `.fvar fid` bound in `lctxN`,
with **ZERO semantic TC hypotheses**! -/
theorem v2Obs_inferFvar_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_infer"
      (v2ObsInferFvarSpec rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.1
  have hAlloc := v2Obs_canon_has_allocTc_clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  have hMemLk : lk_tc_infer ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk8 : minFloor + 8 * stepCost ≤ maxB := by
    have h1 : 8 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, fid, tyE, F,
     hPre, he, hNoDup, hFvarTy, hRdy, heR, hQ⟩
  refine hSound (st, e, ()) m Q X ?_
  dsimp only [v2IndTcInferSpec, v2IndTcExprWrapSpec]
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
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp Rbase) lh := fun hne => by
      cases hPre0.2.2.2.2.2.2.2.1 with
      | nil => exact absurd rfl hne
      | cons _ hc _ _ =>
        exact TwoZoneReach.root (by
          simp only [Rbase, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)
    have hNoDup1 : v2ObsLctxNoDup H1 lctxN :=
      v2ObsLctxNoDup_mono hle01 hInv1.1.1 hPre0.2.2.2.2.2.2.2.1 hLhR0 hNoDup
    have hFvarTy1 : v2ObsLctxFvarTy H1 lctxN fid tyE := by
      obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hFvarTy
      have hRp := fi_lctx_nodes_reach hPre0.2.2.2.2.2.2.2.1 hLhR0 p hp
      have hRdp : HeapReach H (rcSupp Rbase) dp := TwoZoneReach.step hRp (Or.inl ⟨0, [dp, np], _,
        hcP, by simp⟩)
      exact ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp,
        lkTwoZoneCtor_monoOn hle01.to_lkHeapMonoOn hRp hcP,
        lkTwoZoneCtor_monoOn hle01.to_lkHeapMonoOn hRdp hcD,
        liveNatIn_mono_on hle01 (TwoZoneReach.step hRdp (Or.inl ⟨0, [ip, fp, up, tp], _, hcD, by
          simp⟩)) hIdx,
        liveNameIn_mono_on hle01 (heapClosed_reach H _)
          (TwoZoneReach.step hRdp (Or.inl ⟨0, [ip, fp, up, tp], _, hcD, by simp⟩)) hFp,
        liveNameIn_mono_on hle01 (heapClosed_reach H _)
          (TwoZoneReach.step hRdp (Or.inl ⟨0, [ip, fp, up, tp], _, hcD, by simp⟩)) hUp,
        liveExprIn_mono_on hle01 (heapClosed_reach H _)
          (TwoZoneReach.step hRdp (Or.inl ⟨0, [ip, fp, up, tp], _, hcD, by simp⟩)) hTp⟩
    have he1 : LiveExprIn H1 e (.fvar fid) := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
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
    have hInfCall : Γc "lk_tc_infer" t2 [i64] (tcRaw, e, ()) m1
        (fun r m2 => ∃ err2 fuel2 H2 ext2 td2,
          LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 ∧
          (∀ q c, ext1 q = some c → q ≠ td1.c1.es → ext2 q = some c) ∧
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
          ((r.1 ≠ 0#64 ∧ err2 = 0#32 ∧ ∃ rE, LiveExprIn H2 r.1 rE ∧ tyE.eqv rE = true) ∨
           (r.1 = 0#64 ∧ err2 ≠ 0#32))) (fun _ _ _ _ => False) := by
      have hInL2 : "lk_tc_infer" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
        List.mem_map_of_mem hMemLk
      have hNotPre : "lk_tc_infer" ∉ sfV2IndPreFns.map Fn.name := by decide
      refine v2Obs_fb2_lift_l2_to_canon (as := t2) (bs := [i64])
        (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
          lkSfAccHookMod.fns) (minFloor + 8 * stepCost) "lk_tc_infer" t2 [i64] xs m' Q'
          (fun _ _ _ _ => False))
        deps hL2Sub ro hL1Le hInL2 hNotPre (fun _ _ _ _ h => h)
        (fun xs m' Q' _ hs => deps.hSemPlainXMono _
          (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
          (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
            (api.hbmono _ (minFloor + 8 * stepCost) maxB hk8 _ _ _ _ _ _ _ hs)))
        (tcRaw, e, ()) m1 _ _ ?_
      refine v2Obs_fi_lkTcInfer_fvar (R := bagAdd (v2BagOfOptPtr lh) rest)
        (Freg := region (tcRaw + 120#64) (tcCap - 120))
        (Fout := v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)
        api ro (Nat.le_refl _) hk8
        hEnv1 hTc1 hVer1 hLctx1 hNoDup1 hFvarTy1 hCok1 hInv1' hSplit1
        (fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx))
        htc8 (by decide)
        he1 (heapReach_mono_roots (fun q hq => by
          simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR1)
        (by fperm hm1)
        fun r err2 fuel2 H2 ext2 td2 m2 hle12 hKeep12 hSpl2 hEnv2 hTc2 hNg2 _ hCok2 hInv2 hFr2 hm2
          hRes =>
          ⟨err2, fuel2, H2, ext2, td2,
           hle12.anti fun q hq => heapReach_mono_roots (fun x hx => by
             simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq,
           hKeep12, hSpl2, hEnv2, hTc2, hNg2, hCok2, hInv2,
           fun q c hq mx hmx => hFr2 q c hq mx (by fperm hmx), by fperm hm2, hRes⟩
    refine ⟨_, hInfCall, fun r m2 ⟨err2, fuel2, H2, ext2, td2, hle12, hKeep12, hSpl2, hEnv2, hTc2,
      hNg2,
        hCok2, hInv2, hFr2, hm2, hRes⟩ => ?_⟩
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    have hKeepRaw12 : ∀ q c,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
        ext1 q = some c → ext2 q = some c := by
      intro q c hK hq1
      by_cases hqc1 : q = td1.c1.es
      · subst hqc1
        by_cases h0 : td1.c1.es = 0#64
        · exact absurd h0 (fi_ext_some_ne0 (by fperm hm1) hq1)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm1
            fperm hm1 : (td1.c1.mem (H1, ext1) (stRaw + 64#64) ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
                sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                  0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
                cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                td1.c0.mem (H1, ext1) (stRaw + 40#64) ⋆ td1.c2.mem (H1, ext1) (stRaw + 88#64) ⋆
                td1.c3.mem (H1, ext1) (stRaw + 112#64) ⋆ td1.c4.mem (H1, ext1) (stRaw + 136#64) ⋆
                td1.s0.mem (H1, ext1) (stRaw + 160#64) ⋆ td1.s1.mem (H1, ext1) (stRaw + 184#64) ⋆
                cell64 (stRaw + 208#64) td1.envVer ⋆ ed.mem (H1, ext1) envRaw ⋆
                region (tcRaw + 120#64) (tcCap - 120) ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1)
          have hInC : td1.c1.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc1.2.2.2.2.1 h0 hmC
          have hInR : td1.c1.es ∈ mRest := by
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
      · exact hKeep12 q c hq1 hqc1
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

end

#assert_std3 v2Obs_fi_lkTcInfer_fvar
#assert_std3 v2Obs_inferFvar_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeInfer
