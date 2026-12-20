/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CastB7 + ExtraInv` / Prefix-Guided Full-Freeing CPS Chain
(`SingleFile/UnivLoopCastB7ArenaCps`)

Strictly architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) full-freeing CPS lifting chain
(`lkSfCheckDeclsHooksSpec`, `lkSfCheckFileFromEmptySpec`, `lkSfCheckFileModeVSpec`) consuming
**`SfLoopStepSoundCastB7Step`** / **`SfLoopStepSoundPrefixGuided`** (carrying `WFStd3CastB7 ∧
TrEnvCastB7 ∧ EnvFreshAligned ∧ ExtraInv`, e.g., `SfMetaIndState7 ∧ GEnvInv`) and producing
`SfStreamSoundCastB7Ext`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7ArenaCps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Spec Env.Spec Env.Decl Env.ProofsEnv Env.ProofsUpstreamBase Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs TypeChecker.AccelHook
open TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge
open FullWpBadHdr FullWpPlain FullWpL1Check FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpDecode
open UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivHeapDen UnivCanonAxiomsWpBase NativeBinWp
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivSingleFileDeclLoop UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
open UnivLoopCastB7Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Arch-Free `#eval` Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLoopCastB7ArenaCps leaked arch imports: {arch.toList}"

public section

/-! ## 1. Full-Freeing `CastB7 + ExtraInv` / Prefix-Guided CPS Chain -/

/-- **Full-Freeing Prefix-Guided `CastB7` `lkSfCheckDeclsHooksSpec` Soundness:**
threads `SfDeclLoopInvExt (PrefixInv idx)` across `ds` with ZERO `SfTcStateFrameOk` obstruction,
working with real freeing `lkTcStateDestroyExtSpec` (any `SpecMono S_stDest`), and delivering
`SfStreamSoundCastB7Ext (PrefixInv ds.length)`! -/
theorem lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound {CanonAxOk : LkAxiomVal → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStIM : SpecMono S_stInit) (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hStInitPres : ∀ {stRaw : BitVec 64} {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
      {m : Mem 64} {K : Post [i32]}, stRaw ≠ 0#64 →
      (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆ P) m → SfScratchOwned ScratchOwn kept m →
      S_stInit (stRaw, rt, pool, envPtr, ()) m K (fun _ _ _ _ => False) →
      S_stInit (stRaw, rt, pool, envPtr, ()) m (fun (ok, ()) m' => K (ok, ()) m' ∧
        (ok ≠ 0#32 → (LkLiveHeapInvCore rt H0 ⋆ StInitMem stRaw rt pool envPtr ⋆ P) m' ∧
          SfScratchOwned ScratchOwn kept m')) (fun _ _ _ _ => False))
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv StInitMem (ScratchPad 216#64 stRaw)
        (SfScratchOwned ScratchOwn [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) := by
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB7Ext (PrefixInv ds.length)) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (kept := []) (by decide) (by fperm hEmptyMem :
      (LkLiveHeapInvCore rt H0 ⋆ (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        F0)) m0) (fun _ h => by cases h) hbr) fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64; · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢; obtain ⟨hm1a, hOwnSt1, _, _⟩ := hSt1 hs
  have hOwn1 : SfScratchOwned ScratchOwn [(216#64, stRaw)] m1 := fun bp hbp => by
    simp only [List.mem_singleton] at hbp; subst hbp; exact hOwnSt1
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (ScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H0 envPtr {} ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine hStIM _ _ _ _ _ _ (hStInitPres hs hm1 hOwn1 h1) fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2a, hOwn2⟩ := hOk2 hok
  have hm2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆ StInitMem stRaw rt pool envPtr ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ ScratchPad 216#64 stRaw ⋆ F0) m2 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2a
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    have hle := (sfDecodeFilePure_supported hDec).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold sfMaxTableItems at hle; omega)]
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hInv2 : SfDeclLoopInvExt (PrefixInv 0) rt envPtr VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m2 :=
    sfDeclLoopInvExt_empty hExtra0
      (by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm2; fperm hm2)
  have hLpOut := sfDeclLoop_prefixGuided_sound (dsAll := ds) (PrefixInv := PrefixInv) hOutM
    (hStep stRaw) 0 dsP ptrs ds VBudget.empty VBudget.empty VBudget.empty VBudget.empty
    (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 F0 m2
    (fun (rc, ()) m3 => lkCps S_stDest (stRaw, ()) (fun () m4 =>
      lkCps S_free (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3)
    (Nat.zero_le _) rfl (hlenP.trans hdsLen) (sfDecodeFilePure_supported hDec).2
    ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩
    (.empty rfl (fun _ _ h => h)) hPol hInv2 hLive0 hOwn2 hm2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hStDM _ _ _ _ _ _ h3 fun () _ h4 =>
    hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hInv3, _, _, _, _, _⟩ := hRes3 hrc0
  exact sfDeclLoopInvExt_to_streamSoundCastB7Ext hInv3

/-- Concrete `c0Mheap` + `lkTcStateInitExtSpec` specialization of
`lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound`. -/
theorem lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound_ext {CanonAxOk : LkAxiomVal → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {S_stDest : Spec [i64] []} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
        S_declIn S_declOut rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declOut (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) :=
  lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound hDec hPol hExtra0 lkTcStateInitExtSpec_mono
    hStDM hOutM (sfMHeapFrameOk_real rt)
    (fun _ hm hown hpre => lkTcStateInitExtSpec_pres hm hown hpre) hStep hLive0 hEmptyMem hPre

/-- Universal `ExtraInv` specialization of `lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound_ext`
consuming `SfLoopStepSoundCastB7Step`! -/
theorem lkSfCheckDeclsHooksSpec_castB7_ext_sound_ext {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {S_stDest : Spec [i64] []} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
        S_declIn S_declOut rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declOut (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB7Ext ExtraInv))
      (fun _ _ _ _ => False) :=
  lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound_ext (PrefixInv := fun _ => ExtraInv)
    hDec hPol hExtra0 hStDM hOutM
    (fun sR => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep sR)) hLive0 hEmptyMem hPre

/-- **Full-Freeing Prefix-Guided `CastB7` `lkSfCheckFileFromEmptySpec` Soundness** over
`lkEnvDestroyExtSpec` + `lkTcStateInitExtSpec` + ANY `SpecMono S_stDest`. -/
theorem lkSfCheckFileFromEmptySpec_castB7_prefixGuided_sound_ext {CanonAxOk : LkAxiomVal → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {S_stDest : Spec [i64] []} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
        S_declIn S_declOut rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) := by
  have hFileHeap := sfCheckFileEmptyHeapOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB7Ext (PrefixInv ds.length)) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps] at hPre ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hrt] at hPre ⊢
  refine hFileHeap.mheap.mal_mono _ _ _ _ _ _
    (hFileHeap.mheap.mal_pres (kept := []) (by decide) (by fperm hArr0 :
      (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0)
      (fun _ h => by cases h) hPre) fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases henv : envRaw = 0#64
  · rw [ite_eq_left henv] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right henv] at h1 ⊢; obtain ⟨hm1a, _, _, _⟩ := hE1 henv
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (sfScratchPad 64#64 envRaw ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty henv hm1 h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  have hm2' : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ (sfScratchPad 64#64 envRaw ⋆ F0)) m2 := by fperm hm2
  have hDcl := lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound_ext hDec hPol hExtra0 hStDM hOutM
    (hStep envRaw) hLive0 hm2' h2
  refine lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono hStDM hOutM _ _ _ _ _ _ hDcl fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  exact hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

/-- Universal `ExtraInv` specialization of
`lkSfCheckFileFromEmptySpec_castB7_prefixGuided_sound_ext`. -/
theorem lkSfCheckFileFromEmptySpec_castB7_ext_sound_ext {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {S_stDest : Spec [i64] []} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
        S_declIn S_declOut rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB7Ext ExtraInv))
      (fun _ _ _ _ => False) :=
  lkSfCheckFileFromEmptySpec_castB7_prefixGuided_sound_ext (PrefixInv := fun _ => ExtraInv)
    hDec hPol hExtra0 hStDM hOutM
    (fun eR sR => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep eR sR)) hLive0 hArr0 hPre

/-- Generic Mode-V `lkSfCheckFileModeVSpec` lifting core parameterized over any file-check
postcondition `PRes : Prop`. -/
theorem lkSfCheckFileModeVSpec_castB7_core {ro : RoState} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mv outHits : BitVec 64} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]} {PRes : Prop}
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hFileSound : ∀ (blk : BitVec 64) (F4 : Mem 64 → Prop) (m4 : Mem 64) (Kf : Post [i32]),
      (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F4) m4 →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn)
        (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, blk + 400#64, ()) m4 Kf
        (fun _ _ _ _ => False) →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut)
        (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, blk + 400#64, ()) m4
        (fun (rc, ()) m' => Kf (rc, ()) m' ∧ (rc = 0#32 → PRes)) (fun _ _ _ _ => False))
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → PRes)) (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → PRes) := fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileModeVSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨en, Re, hme, hbr⟩; refine ⟨en, Re, hme, ?_⟩
  by_cases hen : en = 0#32; · rw [ite_eq_left hen] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hen] at hbr ⊢
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (kept := []) (by decide) (by fperm hArr0 :
      (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0)
      (fun _ h => by cases h) hbr) fun ⟨blk, ⟨⟩⟩ m1 ⟨h1, hBlk1⟩ => ?_; dsimp only at h1 ⊢
  by_cases hbk : blk = 0#64; · rw [ite_eq_left hbk] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hbk] at h1 ⊢; obtain ⟨hm1a, _, _, _⟩ := hBlk1 hbk
  have hm1sp : (LkLiveHeapInvCore rt H0 ⋆ region blk 216 ⋆
      (region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆ sfScratchPad 448#64 blk ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by
    have s1 := sf_region_split (a := blk) (n₁ := 216) (n₂ := 232) (by decide) (by fperm hm1a)
    have s2 := sf_region_split (a := blk + 216#64) (n₁ := 184) (n₂ := 48) (by decide) (by fperm s1)
    simp only [BitVec.add_assoc] at s2; fperm s2
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _
    (lkTcStateInitExtSpec_pres (kept := []) hm1sp (fun _ h => by cases h) h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2a, _⟩ := hOk2 hok
  rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb, pExec,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Rm, hCb, hEx, hm2, hk3⟩
  let mvM := lkSfModeVSpecMem mv rslNm evNm resOk prodMk csW cs pins numPins en2 pad2
  let mid2 := lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  let mid3 := lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
    lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      resOk prodMk csW cs pExec 0#64 0#64 0#64 0#64 0#64
  have hMvDet : ∀ mA mB, mvM mA → mvM mB → mA = mB := by
    have hEqSep : ∀ {P Q : Mem 64 → Prop}, (∀ a b, P a → P b → a = b) →
        (∀ a b, Q a → Q b → a = b) → ∀ a b, (P ⋆ Q) a → (P ⋆ Q) b → a = b := by
      intro P Q hP hQ a b ha hb
      obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp ha
      obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp hb
      rw [hP _ _ ha1 ha2, hQ _ _ hb1 hb2]
    dsimp only [mvM]; unfold lkSfModeVSpecMem
    repeat apply hEqSep
    all_goals exact fun _ _ h1 h2 => h1.symm.trans h2
  obtain ⟨mL2, mRm2, hu2, hd2, hL2, hRm2⟩ := sep_iff.mp (by fperm hm2 : ((mvM ⋆ mid2) ⋆ Rm) m2)
  obtain ⟨mMv2, mMid2, huL2, hdL2, hMv2, hMid2⟩ := sep_iff.mp hL2
  have hm2Eq : (mvM ⋆ lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
      Eq mRm2) m2 := by
    have h1 : ((mvM ⋆ mid2) ⋆ Eq mRm2) m2 := sep_iff.mpr ⟨mL2, mRm2, hu2, hd2, hL2, rfl⟩
    dsimp only [mid2] at h1; fperm h1
  refine ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb, pExec,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Eq mRm2, hCb, hEx, hm2Eq,
    fun m3 hm3 => ?_⟩
  have hm3Rm : (mvM ⋆ lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        resOk prodMk csW cs pExec 0#64 0#64 0#64 0#64 0#64 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  have hm3Core : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      region (blk + 400#64) 48 ⋆ (sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆
       F0 ⋆ mid3)) m3 := by
    obtain ⟨mL3, mRm3, hu3, hd3, hL3, hRm3⟩ := sep_iff.mp (by fperm hm3 :
      ((mvM ⋆ mid3) ⋆ Eq mRm2) m3)
    obtain ⟨mMv3, mMid3, huL3, hdL3, hMv3, hMid3⟩ := sep_iff.mp hL3
    have hMvEq : mMv3 = mMv2 := hMvDet mMv3 mMv2 hMv3 hMv2
    change mRm2 = mRm3 at hRm3; subst hRm3; subst hMvEq
    have hJoin : ∀ {mX mMid : Mem 64} {P : Mem 64 → Prop} {mL : Mem 64},
        mL.union mRm2 = mX → mL.inter mRm2 = ∅ →
        mMv3.union mMid = mL → mMv3.inter mMid = ∅ → P mMid →
        (P ⋆ Eq (mMv3.union mRm2)) mX := by
      intro mX mMid P mL hu hd huL hdL hPm
      have hsep : (Eq mMid ⋆ (Eq mMv3 ⋆ Eq mRm2)) mX := by
        have ht : ((Eq mMv3 ⋆ Eq mMid) ⋆ Eq mRm2) mX :=
          sep_iff.mpr ⟨mL, mRm2, hu, hd, sep_iff.mpr ⟨mMv3, mMid, huL, hdL, rfl, rfl⟩, rfl⟩
        fperm ht
      obtain ⟨x1, x2, hux, hdx, hx1, hx2⟩ := sep_iff.mp hsep
      obtain ⟨y1, y2, huy, _, hy1, hy2⟩ := sep_iff.mp hx2
      change mMid = x1 at hx1; change mMv3 = y1 at hy1; change mRm2 = y2 at hy2
      subst hx1; subst hy1; subst hy2
      exact sep_iff.mpr ⟨mMid, mMv3.union mRm2, huy ▸ hux, huy ▸ hdx, hPm, rfl⟩
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 184 ∧ k = (blk + 216#64) + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff)
      (fun _ hm => region_mem_iff (by
        have h := lkSfModeVBlockMid_to_region184 (R := emp) (by rw [sep_emp]; fperm hm)
        rwa [sep_emp] at h))
      (by fperm hm2a : ((LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        region (blk + 400#64) 48 ⋆ sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆
        F0) ⋆ region (blk + 216#64) 184) m2)
      (hJoin hu2 hd2 huL2 hdL2 hMid2) (hJoin hu3 hd3 huL3 hdL3 hMid3)
    fperm hRep
  rcases hk3 m3 hm3Rm with ⟨Rhk, hm3Hk, hk4⟩
  obtain ⟨mHk3, mRhk3, huHk, hdHk, hHk3, hRhk3⟩ := sep_iff.mp hm3Hk
  have hm3HkEq : (region (blk + 400#64) 48 ⋆ Eq mRhk3) m3 :=
    sep_iff.mpr ⟨mHk3, mRhk3, huHk, hdHk, hHk3, rfl⟩
  refine ⟨Eq mRhk3, hm3HkEq, fun m4 hm4 => ?_⟩
  have hm4Rhk : (lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 0#64 0#64 0#64 ⋆
      Rhk) m4 := sep_mono_r (fun _ h => h ▸ hRhk3) hm4
  have hm4Core : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      (sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆ F0 ⋆ mid3 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 0#64 0#64 0#64)) m4 := by
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 48 ∧ k = (blk + 400#64) + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff) (fun _ => region_mem_iff)
      (by fperm hm3Core : ((LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆ F0 ⋆ mid3) ⋆
        region (blk + 400#64) 48) m3) hm3HkEq hm4
    fperm hRep
  have hFileOut := hFileSound blk _ m4 _ hm4Core (hk4 m4 hm4Rhk)
  refine lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono hStDM hOutM) _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ m5 ⟨h5, hRes5⟩ => ?_
  have hDone : ∀ m6, lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 →
      lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8 ∧ (rc = 0#32 → PRes)) m7)
        m6 := fun _ hm6 =>
    hStDM _ _ _ _ _ _ hm6 fun () _ hm7 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hm7 fun () m8 hq8 => ⟨hq8, hRes5⟩
  by_cases ho : outHits = 0#64
  · rw [ite_eq_left ho] at h5 ⊢; exact hDone m5 h5
  · rw [ite_eq_right ho] at h5 ⊢; rcases h5 with ⟨hits, oldOut, Rh, hm5, hk6⟩
    exact ⟨hits, oldOut, Rh, hm5, fun m6 hm6 => hDone m6 (hk6 m6 hm6)⟩

/-- Full-freeing prefix-guided `CastB7` `lkSfCheckFileModeVSpec` soundness. -/
theorem lkSfCheckFileModeVSpec_castB7_prefixGuided_sound_ext {CanonAxOk : LkAxiomVal → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {ro : RoState} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mv outHits : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ (blk envRaw stRaw : BitVec 64),
      SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
        S_declIn S_declOut rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) :=
  lkSfCheckFileModeVSpec_castB7_core hStDM hOutM
    (fun blk _ _ _ hm4 h4 => lkSfCheckFileFromEmptySpec_castB7_prefixGuided_sound_ext
      hDec hPol hExtra0 hStDM hOutM (hStep blk) hLive0 hm4 h4) hArr0 hPre

/-- Universal `ExtraInv` specialization of
`lkSfCheckFileModeVSpec_castB7_prefixGuided_sound_ext`. -/
theorem lkSfCheckFileModeVSpec_castB7_ext_sound_ext {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {ro : RoState} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mv outHits : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ (blk envRaw stRaw : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
        S_declIn S_declOut rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB7Ext ExtraInv))
      (fun _ _ _ _ => False) :=
  lkSfCheckFileModeVSpec_castB7_prefixGuided_sound_ext (PrefixInv := fun _ => ExtraInv)
    hDec hPol hExtra0 hStDM hOutM
    (fun blk eR sR => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep blk eR sR))
    hLive0 hArr0 hPre

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound
#assert_std3 lkSfCheckDeclsHooksSpec_castB7_prefixGuided_sound_ext
#assert_std3 lkSfCheckDeclsHooksSpec_castB7_ext_sound_ext
#assert_std3 lkSfCheckFileFromEmptySpec_castB7_prefixGuided_sound_ext
#assert_std3 lkSfCheckFileFromEmptySpec_castB7_ext_sound_ext
#assert_std3 lkSfCheckFileModeVSpec_castB7_core
#assert_std3 lkSfCheckFileModeVSpec_castB7_prefixGuided_sound_ext
#assert_std3 lkSfCheckFileModeVSpec_castB7_ext_sound_ext

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7ArenaCps
