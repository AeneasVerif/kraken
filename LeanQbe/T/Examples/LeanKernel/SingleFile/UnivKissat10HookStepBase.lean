/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Prefix-Guided `lk_sf_check_decl_hooks` → `SfLoopStepSoundPrefixGuided` Base
(`SingleFile/UnivKissat10HookStepBase`)

Architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`, `autoImplicit false`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) prefix-guided
step-transformer generalizing `#86`'s `lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext` and
`sfLoopStepSoundCastB7Step_of_checkDeclHooks_ext` to arbitrary `dsAll : List LkDecl` and
`PrefixInv : Nat → ...`:

1. **Prefix-Indexed Contract:** `DeclAddOutcomeCastB7Prefix`, `AddDeclStepFaithfulPrefix`,
   `SfAddDeclStepProviderPrefixCore`, `sfAddDeclStepProviderPrefix_dispatch`.
2. **Freeing-Safe (`LkLiveHeapExtCore rt`) Hook Step:** `SfAddDeclStepProviderPrefixExt`,
   `sfAddDeclStepProviderPrefixExt_of_induct_compiled7` (via `AddIndLoop7`'s
   `sfAddIndLoop7_induct_half_of_compiled7`), `sfAddDeclStepProviderPrefixExt_of_induct_addIndCore`,
   `lkSfCheckDeclHooksSpec_prefixGuided_sound_ext`, `SfLoopStepSoundPrefixGuidedExt`, and
   `sfLoopStepSoundPrefixGuidedExt_of_checkDeclHooks_ext`.
3. **Standard-Core (`lkConcreteHeapDen rt`) → `SfLoopStepSoundPrefixGuided`:**
   `SfAddDeclStepProviderPrefixStd`, `sfAddDeclStepProviderPrefixStd_of_ext`,
   `lkSfCheckDeclHooksSpec_prefixGuided_sound_std`, and headline
   **`sfLoopStepSoundPrefixGuided_of_checkDeclHooks_ext`** plugging straight into `#96`'s
   `sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Std.Alloc.Spec Std.Alloc.Spec.Slab Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Core.Spec Env Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv
open Env.QuotProofs (lkCps lkCps_mono SpecMono)
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveCicBridge Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Kernel Wp Wp2 FullWpCanon FullWpL1Dec
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileDeclLoop
open UnivPolicyEnforceWpAll hiding SfLoopStepSoundCastBStep
open UnivAddIndSnapWpBase UnivAddIndSnapWpInit UnivAddIndSnapWpOps UnivAddIndSnapWpTop
open UnivMetaIndPreserveBase UnivMetaIndPreserveStepCore UnivMetaIndPreserveStep
open UnivAddIndLoop7Base hiding TrEnvCastB7 DeclAddOutcomeCastB7 SfDeclLoopInvCastB7
open UnivAddIndLoop7Walk
open UnivAddIndLoop7Top hiding SfLoopStepSoundCastB7Step
open UnivLoopCastB7Base hiding SfDeclLoopInvCastB7 SfLoopStepSoundCastB7Step
open UnivTcSnapKissatFinalBase
  (SfIndCoreWiringExt sfAddDeclStepProviderCastB7Ext_induct_of_addIndCore)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard & Private Spatial Helpers -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10HookStepBase leaked arch imports: {arch.toList}"

private theorem sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hp : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hm
  exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hp m1 h1))

private theorem region_mem_base {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : 0 < n) (hr : region a n m) : a ∈ m := (region_mem_iff hr a).mpr ⟨0, hn, by simp⟩
private theorem cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) : a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem sfCheckDecl_eqEnv
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {rt pool st envPtr envP : BitVec 64} {Rest R0 : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (cell64 (st + 16#64) envP ⋆ R0) m)
    (hStM : (StInitMem st rt pool envPtr ⋆ Rest) m) : envP = envPtr := by
  obtain ⟨mS, mR, hu, hd, hS, _⟩ := sep_iff.mp hStM
  obtain ⟨Rs, hRs⟩ := hStHdr hS
  have h16 : (cell64 (st + 16#64) envPtr ⋆
      (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ Rs ⋆ Eq mR)) m := by
    have t : ((cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs) ⋆
      Eq mR) m := sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
    fperm t
  exact sfCell64_agree hm0 h16

private theorem sfCheckDecl_dom23 {ctxRaw opsRaw : BitVec 64} :
    ∀ ma, (region ctxRaw 40 ⋆ region opsRaw 56) ma →
      ∀ k, k ∈ ma ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
  fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h

private theorem sfCheckDecl_dom23b {ctxRaw opsRaw : BitVec 64}
    {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32} :
    ∀ mb, (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) mb →
      ∀ k, k ∈ mb ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
  fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
    (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h

private theorem sfCheckDecl_keptIn2
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64} {RoFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mR, RoFrame mR → bp.2 ∈ mR) :
    let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    ∀ bp ∈ ((56#64, opsRaw) :: (40#64, ctxRaw) :: kept),
      bp.2 = opsRaw ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE := by
  intro ExtFrame bp hbp; simp only [List.mem_cons] at hbp
  rcases hbp with rfl | rfl | hmem
  · exact Or.inl rfl
  · refine Or.inr fun mE hE => sep_mem_of_left (by
      dsimp only [ExtFrame, SfDeclStepExtFrame] at hE; fperm hE :
        ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆ (StInitMem st rt pool envPtr ⋆
          sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mE)
      fun _ ⟨_, _, _, _, hc⟩ => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
  · rcases hKeptSt bp hmem with hStEq | hRoIn
    · refine Or.inr fun mE hE => by
        rw [hStEq]; exact sep_mem_of_left (by
          dsimp only [ExtFrame, SfDeclStepExtFrame] at hE; fperm hE :
            (StInitMem st rt pool envPtr ⋆ ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
              lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆ sfScratchPad 40#64 ctxRaw ⋆
              sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mE)
          fun _ hS => let ⟨Rs, hRs⟩ := hStHdr hS
            sep_mem_of_left (by fperm hRs : (cell64 st rt ⋆
              (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs)) _)
              (fun _ => cell64_mem_base)
    · exact Or.inr fun mE hE => sep_mem_of_left (by
        dsimp only [ExtFrame, SfDeclStepExtFrame] at hE; fperm hE : (RoFrame ⋆
          (StInitMem st rt pool envPtr ⋆ (fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆ sfScratchPad 40#64 ctxRaw ⋆
            sfScratchPad 56#64 opsRaw)) mE) hRoIn

private theorem sfCheckDecl_arrSplit {Core StKeep KeepFrame F' : Mem 64 → Prop}
    {declsPtr p : BitVec 64} {idx : Nat} {ps : List (BitVec 64)} {m' : Mem 64}
    (hMem' : (Core ⋆ StKeep ⋆ (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) ⋆ F') m') :
    (Core ⋆ StKeep ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F')) m' := by
  have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ (Core ⋆ StKeep ⋆ KeepFrame ⋆ F')) m' := by
    fperm hMem'
  have t2 := sep_mono
    (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
      SfDeclsArrayMem declsPtr (idx + 1) ps)
    (fun _ hA => sfDeclsArrayMem_cons_split hA) t1
  fperm t2

public section

/-! ## 1. Prefix-Indexed Headroom-7 Outcome, Step Contract, & Parametric Provider -/

/-- Prefix-indexed headroom-7 declaration outcome: couples `UnivLoopCastB7Base.DeclAddOutcomeCastB7`
with advancement of the caller-supplied step invariant `PrefixInv (idx + 1)`! -/
@[expose] def DeclAddOutcomeCastB7Prefix
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (idx : Nat) (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (decl : LkDecl)
    (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
    (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc decl
    budSub' bud' lkenv' env' oc' ∧
  PrefixInv (idx + 1) budSub' bud' oc' lkenv' env'

/-- Projects `#86`'s `UnivAddIndLoop7Base.DeclAddOutcomeCastB7 GEnvInv` directly into
`DeclAddOutcomeCastB7Prefix PrefixInv idx` given advancement from `GEnvInv + SfMetaIndState7`. -/
theorem declAddOutcomeCastB7_of_addIndLoop7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {idx : Nat} {budSub bud budSub' bud' : VBudget} {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop} {decl : LkDecl}
    (hOut : UnivAddIndLoop7Base.DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc decl
      budSub' bud' lkenv' env' oc')
    (hNext : (∃ Msem', SfMetaIndState7 budSub' bud' env' oc' lkenv' Msem') →
      GEnvInv budSub' bud' env' oc' lkenv' →
      PrefixInv (idx + 1) budSub' bud' oc' lkenv' env') :
    DeclAddOutcomeCastB7Prefix PrefixInv idx budSub bud lkenv env oc decl
      budSub' bud' lkenv' env' oc' :=
  ⟨declAddOutcomeCastB7_to_loopCastB7 hOut, hNext hOut.2.2.2.1 hOut.2.2.2.2.1⟩

/-- Prefix-indexed single-declaration `lk_env_add_decl.body` step contract (generalizing `#86`'s
`AddDeclStepFaithfulCastB7` from uniform `GEnvInv` to step-indexed `PrefixInv idx ↦ idx + 1`!). -/
structure AddDeclStepFaithfulPrefix
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (idx : Nat) (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (decl : LkDecl) (m : Mem 64) : Prop where
  tc_sound_cast :
    ∃ okVal, LkDeclLevelsBound InBound8 bud env okVal decl ∧
      TcSoundOpsBCast InBound8 bud env oc okVal den addrs (Ψ ro) lkenv envPtr
  step_castB7 :
    ∀ {Q : Post [i32]},
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              DeclAddOutcomeCastB7Prefix PrefixInv idx budSub bud lkenv env oc decl
                budSub' bud' lkenv' env' oc'))
        (fun _ _ _ _ => False)

/-- Lifts any `#86` `AddDeclStepFaithfulCastB7 GEnvInv` into `AddDeclStepFaithfulPrefix` at `idx`.
-/
theorem addDeclStepFaithfulPrefix_of_castB7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {idx : Nat} {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {decl : LkDecl} {m : Mem 64}
    (h : AddDeclStepFaithfulCastB7 GEnvInv budSub bud oc Γext Ψ ro den addrs env lkenv rt pool
      envPtr declPtr opsPtr decl m)
    (hNext : ∀ {budSub' bud' : VBudget} {lkenv' : LkEnv} {env' : Spec.VEnv}
      {oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop},
      (∃ Msem', SfMetaIndState7 budSub' bud' env' oc' lkenv' Msem') →
      GEnvInv budSub' bud' env' oc' lkenv' →
      PrefixInv (idx + 1) budSub' bud' oc' lkenv' env') :
    AddDeclStepFaithfulPrefix PrefixInv idx budSub bud oc Γext Ψ ro den addrs env lkenv rt pool
      envPtr declPtr opsPtr decl m where
  tc_sound_cast := h.tc_sound_cast
  step_castB7 := fun hPre =>
    wpRoInd_mono
      (fun ⟨_, ⟨⟩⟩ _ ⟨hq, hok⟩ =>
        ⟨hq, fun hrc =>
          let ⟨bs', b', le', e', oc', hDen', hOut⟩ := hok hrc
          ⟨bs', b', le', e', oc', hDen', declAddOutcomeCastB7_of_addIndLoop7 hOut hNext⟩⟩)
      (fun _ _ _ _ hx => hx) _ m (h.step_castB7 hPre)

/-- **Parametric Prefix-Indexed Step Provider (`SfAddDeclStepProviderPrefixCore`)**:
uniform interface over any concrete `LkConcreteHeapDen rt` (instantiated to freeing-safe
`lkConcreteHeapDenExt rt` and standard-core `lkConcreteHeapDen rt`), advancing
`SfDeclLoopInvExt (PrefixInv idx)` to `DeclAddOutcomeCastB7Prefix PrefixInv idx`! -/
@[expose] def SfAddDeclStepProviderPrefixCore
    (rt : BitVec 64) (Hden : LkConcreteHeapDen rt)
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (idx : Nat) (decl : LkDecl) : Prop :=
  ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI : BitVec 64)
    (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) (m3 : Mem 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H0 m3 →
    SfSupportedDecl decl → SfPhase1DeclPolicy env lkenv decl →
    LiveDeclIn H0 declPtr decl → Roots declPtr → SfScratchOwned ScratchOwn kept m3 →
    let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (∀ bp ∈ kept, bp.2 = opsRaw ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE) →
    (Hden.heapCore H0 ⋆ lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
    ∃ (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs),
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      den.denEnv m3 envPtr lkenv ∧
      (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop), LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
          SfScratchOwned ScratchOwn kept m' ∧
          (SfLiveEnvCore Hden H' envPtr lkenv' ⋆ region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
      AddDeclStepFaithfulPrefix PrefixInv idx budSub bud oc Γext Ψ ro den addrs env lkenv rt pool
        envPtr declPtr opsRaw decl m3

/-- Freeing-safe (`lkConcreteHeapDenExt rt`) prefix-indexed step provider. -/
abbrev SfAddDeclStepProviderPrefixExt
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Nat → LkDecl → Prop :=
  SfAddDeclStepProviderPrefixCore rt (lkConcreteHeapDenExt rt) PrefixInv Γext Ψ ro pool envPtr
    StInitMem ScratchPad ScratchOwn

/-- Standard-core (`lkConcreteHeapDen rt`) prefix-indexed step provider. -/
abbrev SfAddDeclStepProviderPrefixStd
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Nat → LkDecl → Prop :=
  SfAddDeclStepProviderPrefixCore rt (lkConcreteHeapDen rt) PrefixInv Γext Ψ ro pool envPtr
    StInitMem ScratchPad ScratchOwn

/-- Clean per-index `.inductDecl` vs non-inductive dispatcher for any
`SfAddDeclStepProviderPrefixCore` at every `idx < dsAll.length` with `dsAll[idx]? = some d`. -/
theorem sfAddDeclStepProviderPrefix_dispatch
    {rt : BitVec 64} {Hden : LkConcreteHeapDen rt} {dsAll : List LkDecl}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hInd : ∀ idx lpsI np tys isU, idx < dsAll.length →
      dsAll[idx]? = some (.inductDecl lpsI np tys isU) →
      SfAddDeclStepProviderPrefixCore rt Hden PrefixInv Γext Ψ ro pool envPtr StInitMem
        ScratchPad ScratchOwn idx (.inductDecl lpsI np tys isU))
    (hNonInd : ∀ idx d, idx < dsAll.length → dsAll[idx]? = some d →
      SfSupportedDecl d → (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) →
      SfAddDeclStepProviderPrefixCore rt Hden PrefixInv Γext Ψ ro pool envPtr StInitMem
        ScratchPad ScratchOwn idx d)
    {idx : Nat} {d : LkDecl} (hLt : idx < dsAll.length) (hAt : dsAll[idx]? = some d)
    (hSup : SfSupportedDecl d) :
    SfAddDeclStepProviderPrefixCore rt Hden PrefixInv Γext Ψ ro pool envPtr StInitMem
      ScratchPad ScratchOwn idx d := by
  cases d with
  | inductDecl lpsI np tys isU => exact hInd idx lpsI np tys isU hLt hAt
  | axDecl _ => exact hNonInd idx _ hLt hAt hSup (fun _ _ _ _ h => by cases h)
  | defnDecl _ => exact hNonInd idx _ hLt hAt hSup (fun _ _ _ _ h => by cases h)
  | thmDecl _ => exact hNonInd idx _ hLt hAt hSup (fun _ _ _ _ h => by cases h)
  | opaqueDecl _ => exact hNonInd idx _ hLt hAt hSup (fun _ _ _ _ h => by cases h)
  | quotDecl => exact hNonInd idx _ hLt hAt hSup (fun _ _ _ _ h => by cases h)
  | mutualDefnDecl _ => exact False.elim hSup

end

/-- Private parametric core shared by freeing-safe (`LkLiveHeapExtCore rt`) and standard-core
(`LkLiveHeapInvCore rt`) `lkSfCheckDeclHooksSpec` prefix-guided soundness. -/
private theorem lkSfCheckDeclHooksSpec_prefixGuided_core
    {Core : LkHeapMap → Mem 64 → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {rt pool st envPtr declPtr hooks : BitVec 64}
    (hCoreToStd : ∀ {H : LkHeapMap} {lkenv : LkEnv} {P : Mem 64 → Prop} {m : Mem 64},
      (Core H ⋆ lkEnvLiveMem H envPtr lkenv ⋆ P) m →
      SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m)
    (hMalPres : ∀ {H : LkHeapMap} {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
      {sz : BitVec 64} {m : Mem 64} {K : Post [i64]},
      0 < sz.toNat → (Core H ⋆ P) m → SfScratchOwned (sfScratchOwn rt) kept m →
      c0MheapMallocSpec (rt, sz, ()) m K (fun _ _ _ _ => False) →
      c0MheapMallocSpec (rt, sz, ()) m (fun (p, ()) m' => K (p, ()) m' ∧ (p ≠ 0#64 →
        (Core H ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m' ∧
        sfScratchOwn rt sz p m' ∧ SfScratchOwned (sfScratchOwn rt) kept m' ∧
        ∀ bp ∈ kept, p ≠ bp.2)) (fun _ _ _ _ => False))
    (hFreePres : ∀ {H : LkHeapMap} {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
      {sz p : BitVec 64} {m : Mem 64} {K : Post []},
      0 < sz.toNat → p ≠ 0#64 → (Core H ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m →
      sfScratchOwn rt sz p m → SfScratchOwned (sfScratchOwn rt) kept m →
      (∀ bp ∈ kept, bp.2 ≠ p) → c0MheapFreeSpec (rt, p, ()) m K (fun _ _ _ _ => False) →
      c0MheapFreeSpec (rt, p, ()) m (fun () m' => K () m' ∧ (Core H ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m') (fun _ _ _ _ => False))
    (hRepl : ∀ {H : LkHeapMap} {P A1 B1 A2 : Mem 64 → Prop} {dom : BitVec 64 → Prop}
      {kept : List (BitVec 64 × BitVec 64)} {m mw mR : Mem 64},
      (∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k) → (∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k) →
      (Core H ⋆ P ⋆ A1) m → (B1 ⋆ Eq mR) m → (A2 ⋆ Eq mR) mw →
      SfScratchOwned (sfScratchOwn rt) kept m →
      (Core H ⋆ P ⋆ A2) mw ∧ SfScratchOwned (sfScratchOwn rt) kept mw)
    {idx : Nat} {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mR, RoFrame mR → bp.2 ∈ mR)
    (hInv : SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H0 m)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMem : ((Core H0 ⋆ lkEnvLiveMem H0 envPtr lkenv) ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hProv : ∀ (ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (m3 : Mem 64),
      let kept2 := (56#64, opsRaw) :: (40#64, ctxRaw) :: kept
      let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
        opsRaw RoFrame
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H0 m3 →
      SfScratchOwned (sfScratchOwn rt) kept2 m3 →
      (∀ bp ∈ kept2, bp.2 = opsRaw ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE) →
      (Core H0 ⋆ lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
      ∃ (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs),
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        den.denEnv m3 envPtr lkenv ∧
        (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
          ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop), LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            SfScratchOwned (sfScratchOwn rt) kept2 m' ∧
            ((Core H' ⋆ lkEnvLiveMem H' envPtr lkenv') ⋆ region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
        AddDeclStepFaithfulPrefix PrefixInv idx budSub bud oc Γext Ψ ro den addrs env lkenv rt pool
          envPtr declPtr opsRaw decl m3)
    (hPre : lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
          SfDeclLoopInvExt (PrefixInv (idx + 1)) rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          ((Core H' ⋆ lkEnvLiveMem H' envPtr lkenv') ⋆
           StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m' ∧ LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
          env.LE env' ∧ DeclAddOutcomeCastB7Prefix PrefixInv idx budSub bud lkenv env oc decl
            budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hErr : ∀ {R : Prop} (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → R) := fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr :=
    sfCheckDecl_eqEnv hStHdr (by rw [sep_assoc] at hm0; exact hm0) (by fperm hMem)
  subst envP; by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  have hmCore0 : (Core H0 ⋆
      (lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m := by
    fperm hMem
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ (hMalPres (by decide) hmCore0 hOwn0 hbr)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢; by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢; obtain ⟨hm1a, hOwnCx1, hOwnK1, hNeCx⟩ := hCx1 hcx
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) ((40#64, ctxRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem; exact hOwnCx1; exact hOwnK1 bp hmem
  have hm1 : (Core H0 ⋆ (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m1 := by
    fperm hm1a
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ (hMalPres (by decide) hm1 hOwn1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢; by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢; obtain ⟨hm2All, hOwnOp2, hOwnK2, hNeOp⟩ := hOp2 hop
  let kept2 : List (BitVec 64 × BitVec 64) := (56#64, opsRaw) :: (40#64, ctxRaw) :: kept
  have hOwn2 : SfScratchOwned (sfScratchOwn rt) kept2 m2 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem; exact hOwnOp2; exact hOwnK2 bp hmem
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hA, hB, hC, hD, hE, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  obtain ⟨hP3, hOwn3⟩ := hRepl (P := lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)
    sfCheckDecl_dom23 sfCheckDecl_dom23b (by fperm hm2All) hm2Eq hm3 hOwn2
  let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
    opsRaw RoFrame
  have hExt3 : (Core H0 ⋆ lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 := by
    have t1 : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆ (Core H0 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)) m3 := by fperm hP3
    dsimp only [ExtFrame, SfDeclStepExtFrame]
    fperm (sep_mono (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
      lkSfCtxMem ctxRaw st hooks mR fu lE pC m) (fun _ hc => ⟨0#64, 0#64, 0#32, 0#32, hc⟩) t1)
  have hKeptIn2 := sfCheckDecl_keptIn2 hStHdr (rt := rt) (pool := pool) (envPtr := envPtr)
    (hooks := hooks) (ctxRaw := ctxRaw) (opsRaw := opsRaw) hKeptSt
  have hLive3 := hCoreToStd (by fperm hExt3)
  have hInv3 : SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H0 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1,
     sfLiveEnvMem_to_heapInv hLive3, hLive3, hInv.2.2.2.2.2.2⟩
  obtain ⟨den, addrs, _, _, _, _, _, _, _, hDenOut, hStepF⟩ :=
    hProv ctxRaw opsRaw pChk pES pIP pDE pAI m3 ⟨hA, hB, hC, hD, hE⟩ hInv3 hOwn3 hKeptIn2 hExt3
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 (hStepF.step_castB7 (hk3 m3 hm3Rm))
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', lkenv', env', oc', hDen4, hOutP⟩ := hOut4 rfl
    obtain ⟨H4, F4, hLe4, hOwn4, hAll4⟩ := hDenOut lkenv' m4 hDen4
    have hm4Op : (Core H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by
      dsimp only [ExtFrame, SfDeclStepExtFrame] at hAll4
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆ (Core H4 ⋆ region opsRaw 56 ⋆
          sfScratchPad 56#64 opsRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
          StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by fperm hAll4
      fperm (sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1)
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ (hFreePres (sz := 56#64) (by decide) hop hm4Op
        (hOwn4 (56#64, opsRaw) List.mem_cons_self)
        (fun bp hbp => hOwn4 bp (List.mem_cons_of_mem _ hbp))
        (fun bp hbp => (hNeOp bp hbp).symm) h4)
      fun () m5 ⟨h5, hm5, hOwn5⟩ => ?_
    have hm5Cx : (Core H4 ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m5 := by
      fperm hm5
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ (hFreePres (sz := 40#64) (by decide) hcx hm5Cx
        (hOwn5 (40#64, ctxRaw) List.mem_cons_self)
        (fun bp hbp => hOwn5 bp (List.mem_cons_of_mem _ hbp))
        (fun bp hbp => (hNeCx bp hbp).symm) h5)
      fun () m6 ⟨h6, hm6, hOwn6⟩ => ?_
    have hCore6 : ((Core H4 ⋆ lkEnvLiveMem H4 envPtr lkenv') ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) m6 := by fperm hm6
    have hLive6 := hCoreToStd (by fperm hCore6)
    have hEnvLe : env.LE env' := hOutP.1.2.2.2.1
    exact ⟨h6, fun _ => ⟨budSub', bud', oc', lkenv', env', H4, F4,
      ⟨hOutP.1.1, hOutP.1.2.1, hOutP.1.2.2.1,
       ⟨fun n ci h => hEnvLe.1 n ci (hInv.2.2.2.1.1 n ci h),
        fun df h => hEnvLe.2 df (hInv.2.2.2.1.2 df h)⟩,
       sfLiveEnvMem_to_heapInv hLive6, hLive6, hOutP.2⟩,
      hCore6, hOwn6, hLe4, hEnvLe, hOutP⟩⟩
  · refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () _ h5 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () m6 h6 => hErr rc m6 hrc h6

public section

/-! ## 2. Freeing-Safe (`LkLiveHeapExtCore rt`) Prefix-Guided Hook Step & `.inductDecl` Dispatch -/

/-- Prefix-indexed `.inductDecl` freeing-safe provider directly via `AddIndLoop7`'s
`sfAddIndLoop7_induct_half_of_compiled7` (`SfIndPhase1CompiledBridge7` + `SfIndLoop7StepOracle7`)!
-/
theorem sfAddDeclStepProviderPrefixExt_of_induct_compiled7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {idx : Nat} {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hPreMeta : ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv : LkEnv} {env : Spec.VEnv},
      PrefixInv idx budSub bud oc lkenv env →
      (∃ Msem, SfMetaIndState7 budSub bud env oc lkenv Msem) ∧ GEnvInv budSub bud env oc lkenv)
    (hPostMeta : ∀ {budSub' bud' : VBudget} {oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv' : LkEnv} {env' : Spec.VEnv},
      (∃ Msem', SfMetaIndState7 budSub' bud' env' oc' lkenv' Msem') →
      GEnvInv budSub' bud' env' oc' lkenv' →
      PrefixInv (idx + 1) budSub' bud' oc' lkenv' env')
    (hTcAndInd7 : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv : LkEnv) (env : Spec.VEnv) (Msem : VName → List Nat → boundedHierarchy8.Val)
          (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
          (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
          SfLoop7State GEnvInv budSub bud oc lkenv env Msem →
          let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI
          (∃ okVal, LkDeclLevelsBound InBound8 bud env okVal (.inductDecl lpsI np tys isU) ∧
            TcSoundOpsBCast InBound8 bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
          (∀ {m0 : Mem 64} {Q0 : Post [i32]},
            Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False) ↔
            lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
              (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
                (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False)) ∧
          (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
            SfIndOpsRoMatch ro pW pI pC pS pT pD →
            SfIndPhase1CompiledBridge7 budSub Γext Ψ ro Γalg
              (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
                (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
                  ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
                (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
                  SfScratchOwned (sfScratchOwn rt)
                    ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
                env lkenv lpsI)
              env lkenv rt pool envPtr declPtr opsRaw' pW pI pC pS pT pD lpsI np tys) ∧
          SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lpsI np tys) :
    SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) idx (.inductDecl lpsI np tys isU) := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv hSup hPol hDecl hRoot hOwn3 ExtFrame hKeptIn hm3
  obtain ⟨⟨Msem, hMeta7⟩, hGInv⟩ := hPreMeta hInv.2.2.2.2.2.2
  have hTr7 : UnivAddIndLoop7Base.TrEnvCastB7 budSub bud env oc lkenv :=
    ⟨hInv.2.1.wf7, hInv.2.1.consts_tr, hInv.2.1.quot_tr, hInv.2.1.defns_tr⟩
  have hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem :=
    ⟨hInv.1, hTr7, hInv.2.2.1, hMeta7, hGInv⟩
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ := hTcAndInd7 pChk pES pIP pDE pAI ctxRaw hRo
  obtain ⟨hTcInd, hPsiAddInd, hBridge7, hOracle7⟩ :=
    hRest budSub bud oc lkenv env Msem H0 opsRaw declPtr Roots ExtFrame kept hState
  have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m3 envPtr lkenv := by
    have t : ((LkLiveHeapExtCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
      dsimp only [lkConcreteHeapDenExt, lkConcreteHeapDen] at hm3
      rw [h0, h1, h2, h3, h4, h5]; fperm hm3
    have t' := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsRaw H0 envPtr lkenv)
      (fun _ hc => ⟨0#32, 0#32, hc⟩) t
    exact ⟨H0, F0, LkHeapLeOn.refl _ H0, hOwn3, by fperm t'⟩
  have hisU : isU = false := hPol.1
  refine ⟨sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI,
    addrs, h0, h1, h2, h3, h4, h5, hOps3, ?_, hTcInd, ?_⟩
  · intro lkenv' m' hDen'
    obtain ⟨H', F', hLe', hOwn', _, _, hCore'⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
    exact ⟨H', F', hLe', hOwn', hCore'⟩
  · intro Q hPre
    have hHalf := sfAddIndLoop7_induct_half_of_compiled7 hΨm hcs hKeptIn hState hPol.1
      hInv.2.2.2.2.1 hOps3 hDecl (fun _ => hisU ▸ hDecl) hRoot hPol.2.1 hPol.2.2
      hPsiAddInd hBridge7 hOracle7 hPre
    exact wpRoInd_mono
      (fun ⟨_, ⟨⟩⟩ _ ⟨hq, hok⟩ =>
        ⟨hq, fun hrc =>
          let ⟨bs', b', le', e', oc', hDen', hOut⟩ := hok hrc
          ⟨bs', b', le', e', oc', hDen', declAddOutcomeCastB7_of_addIndLoop7 hOut hPostMeta⟩⟩)
      (fun _ _ _ _ hx => hx) _ m3 hHalf.2.2

/-- Prefix-indexed `.inductDecl` freeing-safe provider directly via `AddIndCoreEntry7`
(`sfAddIndLoop7_induct_half_of_addIndCore`, ZERO `SfIndPhase1CompiledBridge` wrapper)! -/
theorem sfAddDeclStepProviderPrefixExt_of_induct_addIndCore
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {idx : Nat} {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hPreMeta : ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv : LkEnv} {env : Spec.VEnv},
      PrefixInv idx budSub bud oc lkenv env →
      (∃ Msem, SfMetaIndState7 budSub bud env oc lkenv Msem) ∧ GEnvInv budSub bud env oc lkenv)
    (hPostMeta : ∀ {budSub' bud' : VBudget} {oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv' : LkEnv} {env' : Spec.VEnv},
      (∃ Msem', SfMetaIndState7 budSub' bud' env' oc' lkenv' Msem') →
      GEnvInv budSub' bud' env' oc' lkenv' →
      PrefixInv (idx + 1) budSub' bud' oc' lkenv' env')
    (hInd : SfIndCoreWiringExt GEnvInv Γext Ψ ro rt pool envPtr lpsI np tys isU) :
    SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) idx (.inductDecl lpsI np tys isU) := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv hSup hPol hDecl hRoot hOwn3 ExtFrame hKeptIn hm3
  obtain ⟨⟨Msem, hMeta7⟩, hGInv⟩ := hPreMeta hInv.2.2.2.2.2.2
  have hInv7 : UnivAddIndLoop7Base.SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H0
      m3 :=
    ⟨hInv.1, ⟨hInv.2.1.wf7, hInv.2.1.consts_tr, hInv.2.1.quot_tr, hInv.2.1.defns_tr⟩,
     hInv.2.2.1, ⟨Msem, hMeta7⟩, hGInv, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1⟩
  have hProv7 := sfAddDeclStepProviderCastB7Ext_induct_of_addIndCore (StInitMem := StInitMem)
    hΨm hcs hInd
  obtain ⟨den, addrs, h0, h1, h2, h3, h4, h5, hDen3, hDenOut, hStep7⟩ :=
    hProv7 budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
      Roots RoFrame F0 kept m3 hRo hInv7 hSup hPol hDecl hRoot hOwn3 hKeptIn hm3
  exact ⟨den, addrs, h0, h1, h2, h3, h4, h5, hDen3, hDenOut,
    addDeclStepFaithfulPrefix_of_castB7 hStep7 hPostMeta⟩

/-- **Prefix-Guided Freeing-Safe `lkSfCheckDeclHooksSpec` Soundness**
(`lkSfCheckDeclHooksSpec_prefixGuided_sound_ext`): exact prefix-indexed generalization of `#86`'s
`lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext` over `LkLiveHeapExtCore rt`, advancing
`SfDeclLoopInvExt (PrefixInv idx)` to `SfDeclLoopInvExt (PrefixInv (idx + 1))`! -/
theorem lkSfCheckDeclHooksSpec_prefixGuided_sound_ext
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {idx : Nat} {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mR, RoFrame mR → bp.2 ∈ mR)
    (hInv : SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H0 m)
    (hSup : SfSupportedDecl decl) (hPol : SfPhase1DeclPolicy env lkenv decl)
    (hDecl : LiveDeclIn H0 declPtr decl) (hRootDecl : Roots declPtr)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hProv : SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem
      sfScratchPad (sfScratchOwn rt) idx decl)
    (hPre : lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
          SfDeclLoopInvExt (PrefixInv (idx + 1)) rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m' ∧ LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
          env.LE env' ∧ DeclAddOutcomeCastB7Prefix PrefixInv idx budSub bud lkenv env oc decl
            budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapExtFrameOk_real rt
  exact lkSfCheckDeclHooksSpec_prefixGuided_core (Core := LkLiveHeapExtCore rt) hStHdr
    (fun h => by
      obtain ⟨Fds, hStd⟩ := sfLiveEnvCore_ext_to_std (P := _)
        (by dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen]; fperm h)
      exact ⟨_ ⋆ Fds, by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hStd ⊢; fperm hStd⟩)
    (fun hsz hC hO hK => hMh.mal_pres hsz hC hO hK)
    (fun hsz hp hC hO hK hNe hF => hMh.free_pres hsz hp hC hO hK hNe hF)
    (fun {H P A1 B1 A2 dom kept' m mw mR} hA hB h1 h2 h3 hO =>
      sep_sameDom_replace_extCoreLocal (P := P) (sfScratchOwned_extLocal hMh.own_local kept')
        hA hB h1 h2 h3 hO)
    hKeptSt hInv hOwn0 hMem (fun ctxRaw opsRaw pChk pES pIP pDE pAI m3 hRo hI3 hO3 hK3 hE3 =>
      hProv budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
        Roots RoFrame F0 _ m3 hRo hI3 hSup hPol hDecl hRootDecl hO3 hK3 hE3) hPre

/-- **Freeing-Safe Prefix-Guided Loop-Step Transformer (`SfLoopStepSoundPrefixGuidedExt`)**:
exact `lkConcreteHeapDenExt rt` twin of `UnivLoopCastB7Base.SfLoopStepSoundPrefixGuided`, directly
compatible with `AddIndLoop7`'s `sfAddIndLoop7_induct_half_of_compiled7` and
`sfAddIndLoop7_induct_half_of_addIndCore`! -/
@[expose] def SfLoopStepSoundPrefixGuidedExt (CanonAxOk : LkAxiomVal → Prop)
    (dsAll : List LkDecl)
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    idx < dsAll.length → dsAll.drop idx = d :: ds → dsAll[idx]? = some d →
    SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H m →
    SfSupportedDecl d → SfDeclPolicyOn CanonAxOk env lkenv d →
    SfDeclsLiveIn (p :: ps) (d :: ds) H → KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvExt (PrefixInv (idx + 1)) rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧ env.LE env' ∧
          UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc d
            budSub' bud' lkenv' env' oc' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- Lifts any per-index `(inductDecl / non-induct)` `SfAddDeclStepProviderPrefixExt` dispatcher
directly into `SfLoopStepSoundPrefixGuidedExt`! -/
theorem sfLoopStepSoundPrefixGuidedExt_of_checkDeclHooks_ext
    {CanonAxOk : LkAxiomVal → Prop} {dsAll : List LkDecl}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    (hInd : ∀ idx lpsI np tys isU, idx < dsAll.length →
      dsAll[idx]? = some (.inductDecl lpsI np tys isU) →
      SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem
        sfScratchPad (sfScratchOwn rt) idx (.inductDecl lpsI np tys isU))
    (hNonInd : ∀ idx d, idx < dsAll.length → dsAll[idx]? = some d →
      SfSupportedDecl d → (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) →
      SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem
        sfScratchPad (sfScratchOwn rt) idx d) :
    SfLoopStepSoundPrefixGuidedExt CanonAxOk dsAll PrefixInv StInitMem KeepFrame
      (SfScratchOwned (sfScratchOwn rt) kept)
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro)) rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hLt _ hAt hInv hSup hPol hLive hOwn
    hMem hPre
  have hStep := lkSfCheckDeclHooksSpec_prefixGuided_sound_ext hStHdr
    (RoFrame := SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) (F0 := F_used)
    (Roots := fun q => q ∈ p :: ps)
    (fun bp hbp => by
      rcases hKeptSt bp hbp with hSt | hK; exact Or.inl hSt
      exact Or.inr fun mR hR => sep_mem_of_left (by fperm hR :
        (KeepFrame ⋆ SfDeclsArrayMem declsPtr idx (p :: ps)) mR) hK)
    hInv hSup (sfDeclPolicyOn_to_phase1 hPol) (sfDeclsLiveIn_head hLive) List.mem_cons_self
    hOwn (by fperm hMem) (sfAddDeclStepProviderPrefix_dispatch hInd hNonInd hLt hAt hSup) hPre
  refine lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, hOut⟩ :=
    hok hrc
  exact ⟨budSub', bud', oc', lkenv', env', H', cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv', hOwn', hEnvLe, hOut.1, sfDeclsLiveIn_tail_mono_on hLive hLe,
    sfCheckDecl_arrSplit hMem'⟩

/-! ## 3. Standard-Core (`lkConcreteHeapDen rt`) Step → `SfLoopStepSoundPrefixGuided` -/

/-- Bridges any freeing-safe `SfAddDeclStepProviderPrefixExt` (including `.inductDecl` via
`sfAddIndLoop7_induct_half_of_compiled7` / `sfAddIndLoop7_induct_half_of_addIndCore`) into
`SfAddDeclStepProviderPrefixStd` whenever the step frame carries `LkLiveHeapExtCore` (separated
`del_stack` invariant). -/
theorem sfAddDeclStepProviderPrefixStd_of_ext
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {idx : Nat} {decl : LkDecl}
    (hExt : SfAddDeclStepProviderPrefixExt PrefixInv Γext Ψ ro rt pool envPtr StInitMem
      ScratchPad ScratchOwn idx decl)
    (hDelSep : ∀ (H0 : LkHeapMap) (P : Mem 64 → Prop) (m3 : Mem 64),
      (LkLiveHeapInvCore rt H0 ⋆ P) m3 →
      ∃ F0', (LkLiveHeapExtCore rt H0 ⋆ P ⋆ F0') m3) :
    SfAddDeclStepProviderPrefixStd PrefixInv Γext Ψ ro rt pool envPtr StInitMem
      ScratchPad ScratchOwn idx decl := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv hSup hPol hDecl hRoot hOwn3 ExtFrame hKeptIn hm3
  obtain ⟨F0', hExtM⟩ := hDelSep H0
    (lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3
    (by dsimp only [lkConcreteHeapDen] at hm3; fperm hm3)
  obtain ⟨den, addrs, h0, h1, h2, h3, h4, h5, hDen3, hDenOut, hStepF⟩ :=
    hExt budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
      Roots RoFrame (F0 ⋆ F0') kept m3 hRo hInv hSup hPol hDecl hRoot hOwn3 hKeptIn
      (by dsimp only [lkConcreteHeapDenExt]; fperm hExtM)
  refine ⟨den, addrs, h0, h1, h2, h3, h4, h5, hDen3, ?_, hStepF⟩
  intro lkenv' m' hDen'
  obtain ⟨H', F', hLe', hOwn', hAll'⟩ := hDenOut lkenv' m' hDen'
  obtain ⟨Fds, hStd⟩ := sfLiveEnvCore_ext_to_std (P := region opsRaw 56 ⋆ ExtFrame ⋆ F')
    (by fperm hAll')
  exact ⟨H', F' ⋆ Fds, hLe', hOwn', by fperm hStd⟩

/-- **Standard-Core Prefix-Guided `lkSfCheckDeclHooksSpec` Soundness**
(`lkSfCheckDeclHooksSpec_prefixGuided_sound_std`): runs `sfMHeapFrameOk_real rt` on
`LkLiveHeapInvCore rt` (`lkConcreteHeapDen rt`, ZERO `SfTcStateFrameOk`!) and advances
`SfDeclLoopInvExt (PrefixInv idx)` to `SfDeclLoopInvExt (PrefixInv (idx + 1))`! -/
theorem lkSfCheckDeclHooksSpec_prefixGuided_sound_std
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {idx : Nat} {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mR, RoFrame mR → bp.2 ∈ mR)
    (hInv : SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H0 m)
    (hSup : SfSupportedDecl decl) (hPol : SfPhase1DeclPolicy env lkenv decl)
    (hDecl : LiveDeclIn H0 declPtr decl) (hRootDecl : Roots declPtr)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hProv : SfAddDeclStepProviderPrefixStd PrefixInv Γext Ψ ro rt pool envPtr StInitMem
      sfScratchPad (sfScratchOwn rt) idx decl)
    (hPre : lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
          SfDeclLoopInvExt (PrefixInv (idx + 1)) rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m' ∧ LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
          env.LE env' ∧ DeclAddOutcomeCastB7Prefix PrefixInv idx budSub bud lkenv env oc decl
            budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  exact lkSfCheckDeclHooksSpec_prefixGuided_core (Core := LkLiveHeapInvCore rt) hStHdr
    (fun h => ⟨_, by dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm h⟩)
    (fun hsz hC hO hK => hMh.mal_pres hsz hC hO hK)
    (fun hsz hp hC hO hK hNe hF => hMh.free_pres hsz hp hC hO hK hNe hF)
    (fun {H P A1 B1 A2 dom kept' m mw mR} hA hB h1 h2 h3 hO =>
      sep_sameDom_replace_coreLocal (P := P) (sfScratchOwned_local hMh.own_local kept')
        hA hB h1 h2 h3 hO)
    hKeptSt hInv hOwn0 hMem
    (fun ctxRaw opsRaw pChk pES pIP pDE pAI m3 hRo hI3 hO3 hK3 hE3 =>
      hProv budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
        Roots RoFrame F0 _ m3 hRo hI3 hSup hPol hDecl hRootDecl hO3 hK3 hE3) hPre

/-- **Headline Prefix-Guided Hook-Step Transformer
(`sfLoopStepSoundPrefixGuided_of_checkDeclHooks_ext`)**: lifts any per-index
`(inductDecl / non-induct)` `SfAddDeclStepProviderPrefixStd` dispatcher directly into
`UnivLoopCastB7Base.SfLoopStepSoundPrefixGuided` (plugging straight into `#96`'s
`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`!). -/
theorem sfLoopStepSoundPrefixGuided_of_checkDeclHooks_ext
    {CanonAxOk : LkAxiomVal → Prop} {dsAll : List LkDecl}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    (hInd : ∀ idx lpsI np tys isU, idx < dsAll.length →
      dsAll[idx]? = some (.inductDecl lpsI np tys isU) →
      SfAddDeclStepProviderPrefixStd PrefixInv Γext Ψ ro rt pool envPtr StInitMem
        sfScratchPad (sfScratchOwn rt) idx (.inductDecl lpsI np tys isU))
    (hNonInd : ∀ idx d, idx < dsAll.length → dsAll[idx]? = some d →
      SfSupportedDecl d → (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) →
      SfAddDeclStepProviderPrefixStd PrefixInv Γext Ψ ro rt pool envPtr StInitMem
        sfScratchPad (sfScratchOwn rt) idx d) :
    SfLoopStepSoundPrefixGuided CanonAxOk dsAll PrefixInv StInitMem KeepFrame
      (SfScratchOwned (sfScratchOwn rt) kept)
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hLt _ hAt hInv hSup hPol hLive hOwn
    hMem hPre
  have hStep := lkSfCheckDeclHooksSpec_prefixGuided_sound_std hStHdr
    (RoFrame := SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) (F0 := F_used)
    (Roots := fun q => q ∈ p :: ps)
    (fun bp hbp => by
      rcases hKeptSt bp hbp with hSt | hK; exact Or.inl hSt
      exact Or.inr fun mR hR => sep_mem_of_left (by fperm hR :
        (KeepFrame ⋆ SfDeclsArrayMem declsPtr idx (p :: ps)) mR) hK)
    hInv hSup (sfDeclPolicyOn_to_phase1 hPol) (sfDeclsLiveIn_head hLive) List.mem_cons_self
    hOwn (by fperm hMem) (sfAddDeclStepProviderPrefix_dispatch hInd hNonInd hLt hAt hSup) hPre
  refine lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, hOut⟩ :=
    hok hrc
  exact ⟨budSub', bud', oc', lkenv', env', H', cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv', hOwn', hEnvLe, hOut.1, sfDeclsLiveIn_tail_mono_on hLive hLe,
    sfCheckDecl_arrSplit hMem'⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 DeclAddOutcomeCastB7Prefix
#assert_std3 declAddOutcomeCastB7_of_addIndLoop7
#assert_std3 AddDeclStepFaithfulPrefix
#assert_std3 addDeclStepFaithfulPrefix_of_castB7
#assert_std3 SfAddDeclStepProviderPrefixCore
#assert_std3 SfAddDeclStepProviderPrefixExt
#assert_std3 SfAddDeclStepProviderPrefixStd
#assert_std3 sfAddDeclStepProviderPrefix_dispatch
#assert_std3 sfAddDeclStepProviderPrefixExt_of_induct_compiled7
#assert_std3 sfAddDeclStepProviderPrefixExt_of_induct_addIndCore
#assert_std3 lkSfCheckDeclHooksSpec_prefixGuided_sound_ext
#assert_std3 SfLoopStepSoundPrefixGuidedExt
#assert_std3 sfLoopStepSoundPrefixGuidedExt_of_checkDeclHooks_ext
#assert_std3 sfAddDeclStepProviderPrefixStd_of_ext
#assert_std3 lkSfCheckDeclHooksSpec_prefixGuided_sound_std
#assert_std3 sfLoopStepSoundPrefixGuided_of_checkDeclHooks_ext

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepBase
