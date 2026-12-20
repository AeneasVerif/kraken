/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7ArenaDrivers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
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
# Wave-E6 Universal Arena `hbody` Bridges & Total-Safety Lift
(`SingleFile/UnivLoopCastB7Arena`)

Strictly architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 lift of `SF-E2b`/`E2c`
Plain & Mode-V universal arena decl-loop soundness (`lk_sf_check_arena_native_plain_hbody_*`,
`lk_sf_check_arena_native_modeV_hbody_*_total_domChecked`, and Pass-2 `withNb` `sfCanonΓWithNb`
bridges) to consume **`SfLoopStepSoundCastB7Step`** (and **`SfLoopStepSoundPrefixGuided`**) —
carrying **`SfDeclLoopInvCastB7`** (`WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7
∧ GEnvInv`) inductively at every declaration step — while delivering BOTH the upgraded
`SfBytesSoundCastB7Ext` postcondition AND the exact `sfUnivStepNativePostCastB` /
`sfUnivNativePostCastB` postconditions!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Spec Env.Spec Env.Decl Env.ProofsEnv Env.ProofsUpstreamBase Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
open TypeChecker.LocalCtx TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.AccelHook TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge
open FullWpBadHdr FullWpPlain
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Check FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain FullWpDecode
open UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivHeapDen UnivCanonAxiomsWpBase NativeBinWp
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivSingleFileDeclLoop UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivLoopCastB7Base UnivLoopCastB7ArenaCps UnivLoopCastB7ArenaDrivers
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 0. Arch-Free `#eval` Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLoopCastB7Arena leaked arch imports: {arch.toList}"

private theorem ul7_prefixSound_to_stepPost {CanonAxOk : LkAxiomVal → Prop}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {ins : NativeInputs} {obs : NativeObs} {bs : List UInt8}
    (hget0 : ins[0]? = some bs)
    (hRes : obs.rc = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧
      SfStreamSoundCastB7Ext (PrefixInv ds.length)) :
    sfUnivStepNativePostCastB CanonAxOk ins obs := by
  unfold sfUnivStepNativePostCastB; rw [hget0]
  intro _ hrc0
  obtain ⟨ds, hPure, hS7⟩ := hRes hrc0
  obtain ⟨budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ :=
    sfStreamSoundCastB7Ext_to_castB8 hS7
  exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩

section CastB7ArenaBridges
variable {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
  {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
include deps api hL2Sub hL1Le hndRt hfl hsc

omit api hL2Sub hfl hsc in
private theorem ul7_plain_nullFile_hbody {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {P : Prop} {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0) (hfp0 : (inBufs[0]!).1 = 0#64) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 → P))
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfArenaAbi, NativeAbi.ofArgs] using hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
  have hfp0' : filePtr = 0#64 := by simpa using hfp0
  subst hfb; subst hsb; subst hfp0'
  have hArgs : nativeArgs [(0#64, ins[0]!)] [(slabPtr, List.replicate slabLen 0)]
      (lkSfArenaAbi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, 0#64, BitVec.ofNat 64 ins[0]!.length,
        0#64, 0#64, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
  rw [hArgs]
  have hmNull : (region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp
       else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ bytes 0#64 ins[0]!) m0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit, ite_eq_left rfl, sep_emp]
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp] at hm
    exact sep_mono (P := Eq ((List.replicate slabLen 0).At slabPtr))
      (fun _ hr => ⟨List.replicate slabLen 0, List.length_replicate, hr.symm⟩)
      (by unfold bytes; fperm hm)
  have hWp := lk_sf_check_arena_native_nullFile_wp deps modeV ro hL1Le hndRt
    (inLen := BitVec.ofNat 64 ins[0]!.length) (mvPtr := 0#64) hmNull
  refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
  rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, _⟩
  have hStepPost : sfUnivStepNativePostCastB CanonAxOk ins ⟨rc64, #[]⟩ := by
    unfold sfUnivStepNativePostCastB; rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  exact ⟨#[], ArenaReadsOuts.empty, hStepPost,
    sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost, fun _ h0 => absurd h0 hrcNe⟩

omit api hL2Sub hfl hsc in
private theorem ul7_modeV_nullFile_hbody {P : Prop}
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 2) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0) (hfp0 : (inBufs[0]!).1 = 0#64) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 → P))
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli2 : inBufs.length = 2 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hmb : mb = ins[1]! := by rw [getElem!_pos ins 1 (by omega)]; exact hgi 1 (by omega)
  have hsb : sb = List.replicate sfSlabLen 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  have hfp0' : filePtr = 0#64 := by simpa using hfp0
  subst hfb; subst hmb; subst hsb; subst hhb; subst hfp0'
  have hArgs : nativeArgs [(0#64, ins[0]!), (mvPtr, ins[1]!)]
      [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV sfSlabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 sfSlabLen, 0#64, BitVec.ofNat 64 ins[0]!.length,
        mvPtr, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]
    rfl
  rw [hArgs]
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hmNull : (region slabPtr (BitVec.ofNat 64 sfSlabLen).toNat ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
        if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
    rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide]
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have hReg : ((bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]!) ⋆
        (region slabPtr sfSlabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate sfSlabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
    · rw [ite_eq_right hh, ite_eq_right hh]
      fperm (sep_mono (P := cell64 hitsPtr 0#64)
        (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
        (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
          region slabPtr sfSlabLen ⋆ emp)) m0))
  have hWp := lk_sf_check_arena_native_nullFile_wp deps modeV ro hL1Le hndRt
    (inLen := BitVec.ofNat 64 ins[0]!.length) (mvPtr := mvPtr) hmNull
  refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
  rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, Rh, hm'⟩
  have hmHits : ∃ Rh', (cell64 hitsPtr 0#64 ⋆ Rh') m' := by
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨_, by fperm hm'⟩
    · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨_, by fperm hm'⟩
  obtain ⟨Rh', hmH⟩ := hmHits
  have hmH' : (Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr) ⋆ Rh') m' := hmH
  have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 (0#64 : BitVec 64).toInt) := by
    have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (by rw [Int.toBytes_length]; decide) hmH'
    rwa [Int.toBytes_length] at h0
  have hStepPost : sfUnivStepNativePostCastB CanonAxOk ins
      ⟨rc64, #[Int.toBytes 8 (0#64 : BitVec 64).toInt]⟩ := by
    unfold sfUnivStepNativePostCastB; rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  exact ⟨#[Int.toBytes 8 (0#64 : BitVec 64).toInt],
    ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (by simpa using hld),
    hStepPost, sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost,
    fun _ h0 => absurd h0 hrcNe⟩

public section

/-! ## 1. Plain `CastB7` `hbody` Bridges & Total Safety -/

/-- Prefix-guided `CastB7` Plain `hbody` bridge over `lkSfArenaAbi slabLen`. -/
theorem lk_sf_check_arena_native_plain_hbody_castB7_prefixGuided_bridge
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStep : ∀ (ds : List LkDecl), sfDecodeFilePure ins[0]! = some ds →
      ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
        SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
          (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
          S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPrePol : sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfPlainArenaSpec S_stDest S_declIn
        (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
        (fun _ _ => True) (fun _ _ _ _ => False))
    (hPreNoPol : ¬ sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfPlainArenaSpec S_stDest S_declOut
        (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
        (fun _ _ => True) (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            ∃ ds, sfDecodeFilePure ins[0]! = some ds ∧
              SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfArenaAbi, NativeAbi.ofArgs] using hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
  subst hfb; subst hsb
  have hget0 : ins[0]? = some ins[0]! := by
    rw [Array.getElem?_eq_getElem (by omega), getElem!_pos ins 0 (by omega)]
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!)] [(slabPtr, List.replicate slabLen 0)]
      (lkSfArenaAbi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        0#64, 0#64, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
  rw [hArgs] at hPrePol hPreNoPol ⊢
  by_cases hPol : sfUnivStepStreamPolicyOk CanonAxOk ins[0]!
  · have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
    have hFileBuf0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp
         else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ emp) m0 := by
      rw [hSlabTn, ite_eq_left rfl, sep_emp, sep_emp]
      dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp] at hm
      exact sep_mono_r (fun _ hr => ⟨List.replicate slabLen 0, List.length_replicate, hr.symm⟩) hm
    have hDrv := lk_sf_check_arena_native_plain_driver_castB7_prefixGuided_wp deps api hL2Sub
      modeV ro hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hPol hExtra0
      (fun ds hD eR sR dp => hStep ds hD slabPtr eR sR dp) (hPrePol hPol)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨_, hRes⟩
    have hStepPost := ul7_prefixSound_to_stepPost (CanonAxOk := CanonAxOk) (PrefixInv := PrefixInv)
      (obs := ⟨rc64, #[]⟩) hget0 hRes
    exact ⟨#[], ArenaReadsOuts.empty, hStepPost,
      sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost, fun _ hrc0 => hRes hrc0⟩
  · refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
    have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
      (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        lkTcStateInitExtSpec_mono hStDM hOutM)
    have hRunM := lkSfRunArenaDecodedSpec_mono_p sfModeVBotSpec_mono hFileM
    have hWp := lk_sf_check_arena_native_wp ro _
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunM lkRtDestroySpec_mono_d2
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
        lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h)
        (sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
          hfl hsc (Nat.le_refl _))
        hStDM hStDXf hStD hOutM hDeclOut sfModeVBotSpec_mono sf3b_has_modeV_bot)
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
        (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ (hPreNoPol hPol)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' _
    have hStepPost : sfUnivStepNativePostCastB CanonAxOk ins ⟨rc64, #[]⟩ := by
      unfold sfUnivStepNativePostCastB; rw [hget0]; exact fun hp _ => absurd hp hPol
    exact ⟨#[], ArenaReadsOuts.empty, hStepPost,
      sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost, fun hp _ => absurd hp hPol⟩

/-- **Universal `CastB7 + ExtraInv` Plain `hbody` Bridge** consuming `SfLoopStepSoundCastB7Step`. -/
theorem lk_sf_check_arena_native_plain_hbody_castB7_bridge
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPrePol : sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfPlainArenaSpec S_stDest S_declIn
        (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
        (fun _ _ => True) (fun _ _ _ _ => False))
    (hPreNoPol : ¬ sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfPlainArenaSpec S_stDest S_declOut
        (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
        (fun _ _ => True) (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext ExtraInv ins[0]!))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_hbody_castB7_prefixGuided_bridge (PrefixInv := fun _ => ExtraInv)
    deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hSlabFit hStDM hStDXf hStD hOutM hDeclOut
    hsz hin hscr hnwi hm hExtra0
    (fun _ _ sp eR sR dp => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep sp eR sR dp))
    hPrePol hPreNoPol

/-- Plain `CastB7 + ExtraInv` total-safety `hbody` bridge consuming `SfLoopStepSoundCastB7Step`. -/
theorem lk_sf_check_arena_native_plain_hbody_castB7_total
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hSafeIn : ∀ slabPtr,
      SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hSafeOut : ∀ slabPtr,
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext ExtraInv ins[0]!))
      (fun _ _ _ _ => False) := by
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · exact ul7_plain_nullFile_hbody deps modeV ro hL1Le hndRt hSlabFit hsz hin
      hscr hm hfp0
  · exact lk_sf_check_arena_native_plain_hbody_castB7_bridge deps api hL2Sub modeV ro hL1Le hndRt
      hfl hsc hSlabFit lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hOutM hDeclOut hsz hin hscr hnwi hm hExtra0 hStep
      (fun _ => lkSfPlainArenaSpec_univ_total_safe_dom hSlabFit hInM hsz hin hscr hnwi hm hfp0
        (fun _ _ _ _ => trivial) hEnvInit hTcInit (hSafeIn _))
      (fun _ => lkSfPlainArenaSpec_univ_total_safe_dom hSlabFit hOutM hsz hin hscr hnwi hm hfp0
        (fun _ _ _ _ => trivial) hEnvInit hTcInit (hSafeOut _))

/-- `SfDeclLoopInvCastB7` (`WFStd3CastB7 ∧ SfMetaIndState7 ∧ GEnvInv`) Plain total-safety lift. -/
theorem lk_sf_check_arena_native_plain_hbody_castB7_metaGEnv_total
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hG0 : GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk (SfMetaInd7GEnvExtraInv GEnvInv) sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hSafeIn : ∀ slabPtr,
      SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hSafeOut : ∀ slabPtr,
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv GEnvInv) ins[0]!))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_hbody_castB7_total deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hSlabFit hInM hOutM hDeclOut hsz hin hscr hnwi hm (sfMetaInd7GEnvExtraInv_empty hG0) hStep
    hEnvInit hTcInit hSafeIn hSafeOut

/-- Exact-signature `sfUnivStepNativePostCastB` Plain `CastB7` drop-in corollary. -/
theorem lk_sf_check_arena_native_plain_hbody_castB7_stepPost_total
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hSafeIn : ∀ slabPtr,
      SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hSafeOut : ∀ slabPtr,
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  wpRoInd_mono (fun _ _ ⟨outs, hRO, hPost, _, _⟩ => ⟨outs, hRO, hPost⟩) (fun _ _ _ _ h => h) _ m0
    (lk_sf_check_arena_native_plain_hbody_castB7_total deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      hSlabFit hInM hOutM hDeclOut hsz hin hscr hnwi hm hExtra0 hStep hEnvInit hTcInit hSafeIn
      hSafeOut)

/-! ## 2. Mode-V `CastB7` `hbody` Bridges & Total Safety (`sfUnivModeVArenaDomChecked`) -/

/-- Prefix-guided `CastB7` Mode-V `hbody` bridge handling `mvPtr = 0` and `mvPtr ≠ 0`. -/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_bridge
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 2) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMv8 : (inBufs[1]!).1 ≠ 0#64 → 8 ≤ ins[1]!.length)
    (hMvTl : (inBufs[1]!).1 ≠ 0#64 →
      ∀ tl rest, univDecU64 ins[1]! = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
        tl ≤ ins[1]!.length)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStep : ∀ (ds : List LkDecl), sfDecodeFilePure ins[0]! = some ds →
      ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
        SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
          (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
          S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hPrePol : sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfModeVArenaSpec ro S_stDest S_declIn
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False))
    (hPreNoPol : ¬ sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfModeVArenaSpec ro S_stDest S_declOut
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            ∃ ds, sfDecodeFilePure ins[0]! = some ds ∧
              SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli2 : inBufs.length = 2 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hmb : mb = ins[1]! := by rw [getElem!_pos ins 1 (by omega)]; exact hgi 1 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  subst hfb; subst hmb; subst hsb; subst hhb
  have hget0 : ins[0]? = some ins[0]! := by
    rw [Array.getElem?_eq_getElem (by omega), getElem!_pos ins 0 (by omega)]
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hMvFit : ins[1]!.length < 2 ^ 64 := by
    have h := hnwi (mvPtr, ins[1]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!), (mvPtr, ins[1]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        mvPtr, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]
    rfl
  rw [hArgs] at hPrePol hPreNoPol ⊢
  have hMkOut : ∀ (m' : Mem 64), (∃ hits Rh, (cell64 hitsPtr hits ⋆ Rh) m') →
      ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfArenaAbiModeV slabLen).outs outs := by
    intro m' ⟨hits, Rh, hmHits⟩
    have hmHits' : (Eq ((Int.toBytes 8 hits.toInt).At hitsPtr) ⋆ Rh) m' := hmHits
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 hits.toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 hits.toInt)
        (by rw [Int.toBytes_length]; decide) hmHits'
      rwa [Int.toBytes_length] at h0
    exact ⟨#[Int.toBytes 8 hits.toInt],
      ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 hits.toInt)
        (by simpa using hld)⟩
  by_cases hPol : sfUnivStepStreamPolicyOk CanonAxOk ins[0]!
  · have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
      change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
        Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
      rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
    have hBufs0 : (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
        region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]; dsimp only [arenaMem] at hm
      rw [sep_emp, sep_emp, hCell0] at hm
      rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
      rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
      have hReg : ((bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]!) ⋆
          (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
        sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
          ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        fperm (sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
            region slabPtr slabLen ⋆ emp)) m0))
    by_cases hmv0 : mvPtr = 0#64
    · subst hmv0
      have hFileBuf0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
          (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
          (bytes 0#64 ins[1]! ⋆
            if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by fperm hBufs0
      have hDrv := lk_sf_check_arena_native_plain_driver_castB7_prefixGuided_wp deps api hL2Sub
        modeV ro hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hPol
        hExtra0 (fun ds hD eR sR dp => hStep ds hD slabPtr 0#64 eR sR dp)
        (ul7_modeVArenaSpec_to_plain_of_mvZero (hPrePol hPol))
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
      rintro ⟨rc64, ⟨⟩⟩ m' ⟨hH, hRes⟩
      obtain ⟨outs, hRO⟩ := hMkOut m' hH
      have hStepPost := ul7_prefixSound_to_stepPost (CanonAxOk := CanonAxOk)
        (PrefixInv := PrefixInv) (obs := ⟨rc64, outs⟩) hget0 hRes
      exact ⟨outs, hRO, hStepPost, sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost,
        fun _ hrc0 => hRes hrc0⟩
    · have hDrv := lk_sf_check_arena_native_modeV_driver_castB7_prefixGuided_wp deps api hL2Sub
        modeV ro hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hmv0 hBsFit
        (hMv8 (by simpa using hmv0)) hMvFit (hMvTl (by simpa using hmv0)) hBufs0 hPol hExtra0
        (fun ds hD blk eR sR dp => hStep ds hD slabPtr (blk + 400#64) eR sR dp) (hPrePol hPol)
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
      rintro ⟨rc64, ⟨⟩⟩ m' ⟨hH, hRes⟩
      obtain ⟨outs, hRO⟩ := hMkOut m' hH
      have hStepPost := ul7_prefixSound_to_stepPost (CanonAxOk := CanonAxOk)
        (PrefixInv := PrefixInv) (obs := ⟨rc64, outs⟩) hget0 (fun h0 => (hRes h0).1)
      exact ⟨outs, hRO, hStepPost, sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost,
        fun _ hrc0 => (hRes hrc0).1⟩
  · refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
    have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
      (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        lkTcStateInitExtSpec_mono hStDM hOutM)
    have hMvM := lkSfCheckFileModeVSpec_mono ro lkTcStateInitExtSpec_mono hStDM hFileM
    have hStI := sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _)
    have hModeV := sf3b_has_check_file_mode_v_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
    have hRun := sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
      hMvM hModeV
    have hWp := lk_sf_check_arena_native_wp ro _
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2
      (lkSfRunArenaDecodedSpec_mono_p hMvM hFileM) lkRtDestroySpec_mono_d2
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      hRun
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
        (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ (hPreNoPol hPol)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' hH
    obtain ⟨outs, hRO⟩ := hMkOut m' hH
    have hStepPost : sfUnivStepNativePostCastB CanonAxOk ins ⟨rc64, outs⟩ := by
      unfold sfUnivStepNativePostCastB; rw [hget0]; exact fun hp _ => absurd hp hPol
    exact ⟨outs, hRO, hStepPost, sfUnivStepNativePostCastB_to_sfUnivNativePostCastB hStepPost,
      fun hp _ => absurd hp hPol⟩

/-- **Universal `CastB7 + ExtraInv` Mode-V `hbody` Bridge** consuming `SfLoopStepSoundCastB7Step`.
-/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_bridge
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 2) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMv8 : (inBufs[1]!).1 ≠ 0#64 → 8 ≤ ins[1]!.length)
    (hMvTl : (inBufs[1]!).1 ≠ 0#64 →
      ∀ tl rest, univDecU64 ins[1]! = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
        tl ≤ ins[1]!.length)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hPrePol : sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfModeVArenaSpec ro S_stDest S_declIn
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False))
    (hPreNoPol : ¬ sfUnivStepStreamPolicyOk CanonAxOk ins[0]! →
      lkSfModeVArenaSpec ro S_stDest S_declOut
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext ExtraInv ins[0]!))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_bridge (PrefixInv := fun _ => ExtraInv)
    deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hSlabFit hStDM hStDXf hStD hOutM hDeclOut
    hsz hin hscr hnwi hMv8 hMvTl hm hExtra0
    (fun _ _ sp hk eR sR dp => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep sp hk eR sR dp))
    hPrePol hPreNoPol

/-- **Prefix-Guided Mode-V `CastB7` Total-Safety `hbody` Bridge** (`sfUnivModeVArenaDomChecked`).
-/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_total_domChecked
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStep : ∀ (ds : List LkDecl), sfDecodeFilePure ins[0]! = some ds →
      ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
        SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
          (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
          S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            ∃ ds, sfDecodeFilePure ins[0]! = some ds ∧
              SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) := by
  have hDomSafe : sfUnivModeVArenaDomSafe ins = true :=
    sfUnivModeVArenaDomChecked_eq_safe ▸ hDom
  obtain ⟨hsz, hMv8, hMvTl⟩ := sfUnivModeVArenaDomChecked_extract_guards hDom
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · exact ul7_modeV_nullFile_hbody deps modeV ro hL1Le hndRt hsz hin hscr hm
      hfp0
  · exact lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_bridge deps api hL2Sub modeV ro
      hL1Le hndRt hfl hsc (by decide) lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hOutM hDeclOut hsz hin hscr hnwi (fun _ => hMv8) (fun _ => hMvTl) hm hExtra0 hStep
      (fun _ => lkSfModeVArenaSpec_univ_total_safe_domSafe hInM hDomSafe hin hscr hnwi hm hfp0
        hCb hEx (fun _ _ _ _ => trivial) hEnvInit hTcInit hMvTcInit hMvTcLoc
        hSafePlainIn hSafeMvIn)
      (fun _ => lkSfModeVArenaSpec_univ_total_safe_domSafe hOutM hDomSafe hin hscr hnwi hm hfp0
        hCb hEx (fun _ _ _ _ => trivial) hEnvInit hTcInit hMvTcInit hMvTcLoc
        hSafePlainOut hSafeMvOut)

/-- **Master `CastB7 + ExtraInv` Mode-V Total-Safety `hbody` Bridge** (`sfUnivModeVArenaDomChecked`,
consuming `SfLoopStepSoundCastB7Step`!). -/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_total_domChecked
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext ExtraInv ins[0]!))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_total_domChecked
    (PrefixInv := fun _ => ExtraInv) deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hInM hOutM
    hDeclOut hDom hin hscr hnwi hCb hEx hm hExtra0
    (fun _ _ sp hk eR sR dp => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep sp hk eR sR dp))
    hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

end

end CastB7ArenaBridges

section WithNbBridges
variable {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
  {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
  (bins : List NativeBinCb.VerifiedNativeBin)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
  {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
  {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
  {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
  {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
  (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
  (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
    "lk_sf_check_decl_hooks" S_declOut)
  {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
  (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
  (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
  (hnwi : ArenaNoWrap inBufs)
  (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
  (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
  (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
  (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
  (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
    stRaw ≠ 0#64 → envRaw ≠ 0#64 →
    lkDecodeModel.denName st nm lkKernelFreshName →
    TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
  (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
    blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
    MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
  (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
    SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
  (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
    SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty
      (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
  (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
    SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty
      (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
  (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
    ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
      blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
      1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
      SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv
        (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
        (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
          pes mvM)
        (fun q => q = blk ∨ q = pins))
  (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
    ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
      blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
      1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv
        (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
        (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
          pes mvM)
        (fun q => q = blk ∨ q = pins))
include deps api hL2Sub hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm
  hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

public section

/-! ## 3. Pass-2 NativeBin (`sfCanonΓWithNb`) Mode-V `CastB7` Total-Safety Lifts -/

/-- Pass-2 `sfCanonΓWithNb` `CastB7 + ExtraInv` Mode-V total-safety bridge. -/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_withNb_total_domChecked
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext ExtraInv ins[0]!))
      (fun _ _ _ _ => False) :=
  wpRoInd_sfCanonΓ_to_withNb deps ro bins
    (lk_sf_check_arena_native_modeV_hbody_castB7_total_domChecked deps api hL2Sub true ro
      hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hExtra0 hStep
      hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut)

/-- **Pass-2 NativeBin (`sfCanonΓWithNb`) `SfDeclLoopInvCastB7` (`WFStd3CastB7 ∧ SfMetaIndState7 ∧
GEnvInv`) Master Mode-V Total-Safety Bridge!** -/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_metaGEnv_withNb_total_domChecked
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hG0 : GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk (SfMetaInd7GEnvExtraInv GEnvInv) sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv GEnvInv) ins[0]!))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB7_withNb_total_domChecked deps api hL2Sub ro bins
    hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hEnvInit hTcInit
    hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut
    (sfMetaInd7GEnvExtraInv_empty hG0) hStep

/-- **Pass-2 NativeBin (`sfCanonΓWithNb`) Prefix-Guided Mode-V `CastB7` Total-Safety Bridge.** -/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_withNb_total_domChecked
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStep : ∀ (ds : List LkDecl), sfDecodeFilePure ins[0]! = some ds →
      ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
        SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
          (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
          S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩ ∧
          (sfUnivStepStreamPolicyOk CanonAxOk ins[0]! → rets.1 = 0#64 →
            ∃ ds, sfDecodeFilePure ins[0]! = some ds ∧
              SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) :=
  wpRoInd_sfCanonΓ_to_withNb deps ro bins
    (lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_total_domChecked deps api hL2Sub
      true ro hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hExtra0 hStep
      hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut)

/-- Exact-signature `sfUnivStepNativePostCastB` Mode-V `withNb` drop-in corollary. -/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  wpRoInd_mono (fun _ _ ⟨outs, hRO, hPost, _, _⟩ => ⟨outs, hRO, hPost⟩) (fun _ _ _ _ h => h) _ m0
    (lk_sf_check_arena_native_modeV_hbody_castB7_withNb_total_domChecked deps api hL2Sub ro bins
      hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hEnvInit hTcInit
      hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut hExtra0 hStep)

/-- Exact-signature `sfUnivNativePostCastB` Mode-V `withNb` drop-in corollary. -/
theorem lk_sf_check_arena_native_modeV_hbody_castB7_withNb_univPost_total_domChecked
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  wpRoInd_mono (fun _ _ ⟨outs, hRO, _, hPost, _⟩ => ⟨outs, hRO, hPost⟩) (fun _ _ _ _ h => h) _ m0
    (lk_sf_check_arena_native_modeV_hbody_castB7_withNb_total_domChecked deps api hL2Sub ro bins
      hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hEnvInit hTcInit
      hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut hExtra0 hStep)

end

end WithNbBridges

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lk_sf_check_arena_native_plain_hbody_castB7_prefixGuided_bridge
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB7_bridge
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB7_total
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB7_metaGEnv_total
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB7_stepPost_total
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_bridge
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_bridge
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_total_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_total_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_withNb_total_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_metaGEnv_withNb_total_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_withNb_total_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB7_withNb_univPost_total_domChecked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
