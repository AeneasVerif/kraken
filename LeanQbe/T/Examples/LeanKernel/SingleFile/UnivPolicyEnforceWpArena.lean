/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Full-Freeing 19-Rule CastB Step-Indexed Arena Driver & Total-Safety Bridge
(`SingleFile/UnivPolicyEnforceWpArena`)

100% architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E (`SF-E2c` Round-2)
capstone closing `[P0-1]`, `[P1-1]`, and `[P2-2]`:

1. **`[P2-2]` Domain Equivalence Bridge to `SF-E2b`:**
   - `sfMvHeaderSafeBool_eq_modeVBlobHeaderSafe : sfMvHeaderSafeBool = sfModeVBlobHeaderSafe`
   - `sfUnivModeVArenaDomChecked_eq_safe : sfUnivModeVArenaDomChecked = sfUnivModeVArenaDomSafe`
2. **`[P0-1, P1-1]` Full-Freeing 19-Rule CastB Step-Indexed CPS Chain (ZERO `SfTcStateFrameOk`!):**
   - `lkSfCheckDeclsHooksSpec_castB_stepPolicy_sound_bounded_ext`
   - `lkSfCheckFileFromEmptySpec_castB_stepPolicy_sound_bounded_ext`
   - `lkSfCheckFileModeVSpec_castB_stepPolicy_sound_bounded_ext`
   over `c0MheapMallocSpec`, `c0MheapFreeSpec`, `sfEnvInitSpec`, `lkEnvDestroyExtSpec`,
   `lkTcStateInitExtSpec`, and ANY `SpecMono S_stDest` (including real freeing
   `lkTcStateDestroyExtSpec`!).
3. **`[P1-1]` Top-Level Plain & Mode-V Arena Drivers in `sfCanonΓ` (`Ψ := sfAdCodeSpec Γplain Γ`):**
   - `lk_sf_check_arena_native_plain_driver{_ext}_castB_stepPolicy_wp`
   - `lk_sf_check_arena_native_modeV_driver{_ext}_castB_stepPolicy_wp`
   genuinely consuming non-vacuous `sfUnivStepStreamPolicyOk` + `SfLoopStepSoundCastBStep`!
4. **`[P1-1]` Non-Vacuous `sfUnivStepNativePostCastB` `hbody` Bridges + `SF-E2b` Total Safety +
   Concrete `#[bs_kissat, mv_kissat]` Zero-Hyp Specialization:**
   - `lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_{bridge,total}`
   - `lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_{bridge,total_domChecked}`
   - `lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_withNb_total_domChecked`
   - `lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_zeroHyp` (`0` domain hyps,
     `0` policy hyps, `0` `hPreNoPol`!)
   - `lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_total_zeroHyp` (`0` domain hyps,
     `0` policy hyps, `0` `hPrePol`/`hPreNoPol`, `0` `S_stDest`, `0` `filePtr ≠ 0#64`!)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Spec Env.Spec Env.Decl Env.ProofsEnv Env.ProofsUpstreamBase Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.Proofs TypeChecker.AccelHook TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpBadHdr FullWpPlain
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Check FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain FullWpDecode
open UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivHeapDen UnivCanonAxiomsWpBase NativeBinWp
open UnivAddDeclCoreWpBase UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivSingleFileDeclLoop UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
open scoped LeanQbe.T.FC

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
    throwError "SingleFile.UnivPolicyEnforceWpArena leaked arch imports: {arch.toList}"

public section

/-! ## 1. `[P2-2]` Domain Equivalence Bridge to `SF-E2b` (`sfUnivModeVArenaDomSafe`) -/

/-- `sfMvHeaderSafeBool` (`SF-E2c`) and `sfModeVBlobHeaderSafe` (`SF-E2b`) are definitionally
equal! -/
theorem sfMvHeaderSafeBool_eq_modeVBlobHeaderSafe :
    sfMvHeaderSafeBool = sfModeVBlobHeaderSafe := rfl

/-- **`[P2-2]` Exact Extensional Equivalence (`SF-E2c` ↔ `SF-E2b`):**
`sfUnivModeVArenaDomChecked` and `sfUnivModeVArenaDomSafe` define the EXACT same decidable
`NativeDom`! -/
theorem sfUnivModeVArenaDomChecked_eq_safe :
    sfUnivModeVArenaDomChecked = sfUnivModeVArenaDomSafe := by
  funext ins
  unfold sfUnivModeVArenaDomChecked sfUnivModeVArenaDomSafe lkSfArenaDom
  dsimp only
  cases ins[1]? with
  | none => rfl
  | some mv =>
    rw [sfMvHeaderSafeBool_eq_modeVBlobHeaderSafe]
    cases hs : sfModeVBlobHeaderSafe mv with
    | false => simp [hs]
    | true => simp [hs, (sfModeVBlobHeaderSafe_sound hs).1]

/-! ## 2. `[P0-1, P1-1]` Full-Freeing 19-Rule CastB Step-Indexed CPS Chain -/

/-- **Full-Freeing 19-Rule CastB Step-Indexed `lkSfCheckDeclsHooksSpec` Soundness** over
`sfMHeapFrameOk_real rt` + `lkTcStateInitExtSpec` + ANY `SpecMono S_stDest` (ZERO
`SfTcStateFrameOk` / `stDest_pres` obstruction — works with real freeing `lkTcStateDestroyExtSpec`!)
-/
theorem lkSfCheckDeclsHooksSpec_castB_stepPolicy_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declOut (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) :=
  lkSfCheckDeclsHooksSpec_castB_stepPolicy_sound_bounded hDec hPol lkTcStateInitExtSpec_mono hStDM
    hOutM (sfMHeapFrameOk_real rt) (fun _ hm hown hpre => lkTcStateInitExtSpec_pres hm hown hpre)
    hStep hLive0 hEmptyMem hPre

/-- **Full-Freeing 19-Rule CastB Step-Indexed `lkSfCheckFileFromEmptySpec` Soundness** over
`lkEnvDestroyExtSpec` + `lkTcStateInitExtSpec` + ANY `SpecMono S_stDest`! -/
theorem lkSfCheckFileFromEmptySpec_castB_stepPolicy_sound_bounded_ext
    {CanonAxOk : LkAxiomVal → Prop} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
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
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hFileHeap := sfCheckFileEmptyHeapOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB8) :=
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
  have hDcl := lkSfCheckDeclsHooksSpec_castB_stepPolicy_sound_bounded_ext hDec hPol hStDM hOutM
    (hStep envRaw) hLive0 hm2' h2
  refine lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono hStDM hOutM _ _ _ _ _ _ hDcl fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  exact hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

end

private theorem pe_checkFileModeV_core {ro : RoState} {S_stDest : Spec [i64] []}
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

public section

/-- **Full-Freeing 19-Rule CastB Step-Indexed `lkSfCheckFileModeVSpec` Soundness** over
`lkTcStateInitExtSpec` + `lkEnvDestroyExtSpec` + ANY `SpecMono S_stDest`! -/
theorem lkSfCheckFileModeVSpec_castB_stepPolicy_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {ro : RoState} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mv outHits : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ (blk envRaw stRaw : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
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
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) :=
  pe_checkFileModeV_core hStDM hOutM
    (fun blk _ _ _ hm4 h4 => lkSfCheckFileFromEmptySpec_castB_stepPolicy_sound_bounded_ext
      hDec hPol hStDM hOutM (hStep blk) hLive0 hm4 h4) hArr0 hPre

end

/-! ## 3. `[P1-1]` Top-Level Plain & Mode-V Arena Drivers in `sfCanonΓ` -/

private theorem pe_sfWriteOptU64_mono {a v : BitVec 64} {m : Mem 64} {K1 K2 : Mem 64 → Prop}
    (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU64 a v m K1) : sfWriteOptU64 a v m K2 := by
  dsimp only [sfWriteOptU64] at h ⊢; by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

private theorem pe_bagOfNzList_pos_of_mem {p : BitVec 64} {ps : List (BitVec 64)}
    (hm : p ∈ ps) (hne : p ≠ 0#64) : 0 < bagOfNzList ps p := by
  induction ps with
  | nil => cases hm
  | cons hd tl ih =>
    dsimp only [bagOfNzList]; by_cases h0 : hd = 0#64
    · rw [ite_eq_left h0]; rcases List.mem_cons.mp hm with rfl | htl
      · exact absurd h0 hne
      · exact ih htl
    · rw [ite_eq_right h0]; dsimp only [bagAdd, bagSingle]
      rcases List.mem_cons.mp hm with rfl | htl; · simp; omega
      · have := ih htl; omega

private theorem pe_sep_tighten_r {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mR, (A ⋆ Eq mR) m ∧ B mR :=
  let ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp h; ⟨mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA, rfl⟩, hB⟩

private theorem pe_modeVArenaSpec_to_plain_of_mvZero {ro : RoState}
    {S_stDest : Spec [i64] []} {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {slabPtr slabLen filePtr fileLen outHits : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (h : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, fileLen, 0#64, outHits, ()) m Q (fun _ _ _ _ => False)) :
    lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, fileLen, 0#64, outHits, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfModeVArenaSpec, lkSfPlainArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at h ⊢
  refine pe_sfWriteOptU64_mono (fun m1 h1 => ?_) h
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact h1
  rw [ite_eq_right hsp] at h1 ⊢
  refine lkRtInitSpec_mono_d2 _ _ _ _ _ _ h1 fun () _ h2 =>
    lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _ h2 fun ⟨ok, ⟨⟩⟩ _ h3 => ?_
  dsimp only at h3 ⊢; by_cases hok : ok = 0#64; · rw [ite_eq_left hok] at h3 ⊢; exact h3
  rw [ite_eq_right hok] at h3 ⊢; unfold lkSfRunArenaDecodedSpec at h3 ⊢; dsimp only [lkCps] at h3 ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h3 fun ⟨ab, ⟨⟩⟩ _ h4 => ?_; dsimp only at h4 ⊢
  by_cases hab : ab = 0#64; · rw [ite_eq_left hab] at h4 ⊢; exact h4
  rw [ite_eq_right hab] at h4 ⊢
  rcases h4 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm4, hk5⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm4, fun m5 hm5 =>
    univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ (hk5 m5 hm5) fun ⟨drc, ⟨⟩⟩ _ h6 => by
      dsimp only at h6 ⊢; by_cases hdrc : drc ≠ 0#32
      · rw [ite_eq_left hdrc] at h6 ⊢; exact h6
      · rw [ite_eq_right hdrc, ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at h6 ⊢
        exact h6⟩

private theorem pe_runArenaDecodedSpec_mono_conj
    {S_mv S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    (hMvM : SpecMono S_mv) (hPlM : SpecMono S_plain) :
    SpecMono (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel))
      (specConj (univDecodeModeVBlobSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel))
      S_mv S_plain (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)) := by
  rintro ⟨rt0, fp, fl, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hab : ab = 0#64; · rw [ite_eq_left hab] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hab] at h1 ⊢
  rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, fun m2 hm2 => ?_⟩
  refine specConj_mono _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h3 ⊢; exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 => hi _ m4
  rw [ite_eq_right hdrc] at h3 ⊢
  have hTail : ∀ (rc : BitVec 32) (m4 : Mem 64),
      lkCps (univFreeModeVSpecSpec lkDecodeModel) (rt0, ab + 16#64, ()) (fun () m5 =>
        ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
          lkCps (univFreeObjArraySpec lkDecodeModel) (rt0, d5, n5, ()) (fun () m6 =>
            lkCps c0MheapFreeSpec (rt0, ab, ()) (fun () m7 => Q1 (rc.setWidth 64, ()) m7) m6) m5)
        m4 →
      lkCps (univFreeModeVSpecSpec lkDecodeModel) (rt0, ab + 16#64, ()) (fun () m5 =>
        ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
          lkCps (univFreeObjArraySpec lkDecodeModel) (rt0, d5, n5, ()) (fun () m6 =>
            lkCps c0MheapFreeSpec (rt0, ab, ()) (fun () m7 => Q2 (rc.setWidth 64, ()) m7) m6) m5)
        m4 := fun _ _ h4 =>
    univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
      ⟨d5, n5, Rd5, hm5, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h5 fun () _ h6 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩
  by_cases hmv : mv ≠ 0#64
  · rw [ite_eq_left hmv] at h3 ⊢
    refine specConj_mono _ _ _ _ _ _ h3 fun ⟨mrc, ⟨⟩⟩ _ ⟨decls, nDecls, Rd, hm3b, h3b⟩ =>
      ⟨decls, nDecls, Rd, hm3b, by
        by_cases hmrc : mrc ≠ 0#32
        · rw [ite_eq_left hmrc] at h3b ⊢
          exact univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h3b fun () _ h4 =>
            c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 => hi _ m5
        · rw [ite_eq_right hmrc] at h3b ⊢
          exact hMvM _ _ _ _ _ _ h3b fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4⟩
  · rw [ite_eq_right hmv] at h3 ⊢; rcases h3 with ⟨decls, nDecls, Rd, hm3, hPl⟩
    exact ⟨decls, nDecls, Rd, hm3, hPlM _ _ _ _ _ _ hPl fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4⟩

section StepPolicyDrivers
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

private theorem pe_plain_driver_core
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {PRes : List LkDecl → Prop}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hFileSound : ∀ (ds : List LkDecl) (declsPtr : BitVec 64) (ptrs : List (BitVec 64))
      (H0 : LkHeapMap) (F0 : Mem 64 → Prop) (mC : Mem 64) (Kf : Post [i32]),
      sfDecodeFilePure bs = some ds → SfDeclsLiveIn ptrs ds H0 →
      (LkLiveHeapInvCore slabPtr H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) mC →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn)
        (slabPtr, 0#64, declsPtr, BitVec.ofNat 64 ds.length, 0#64, ()) mC Kf
        (fun _ _ _ _ => False) →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut)
        (slabPtr, 0#64, declsPtr, BitVec.ofNat 64 ds.length, 0#64, ()) mC
        (fun (rc, ()) m' => Kf (rc, ()) m' ∧ (rc = 0#32 → PRes ds)) (fun _ _ _ _ => False))
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds))
      (fun _ _ _ _ => False) := by
  refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono hStDM hOutM)
  have hRunM := lkSfRunArenaDecodedSpec_mono_p sfModeVBotSpec_mono hFileM
  refine lk_sf_check_arena_native_wp ro _ _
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
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ ?_
  dsimp only [lkSfPlainArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at hPre ⊢
  refine pe_sfWriteOptU64_mono (fun m1 ⟨h1, Rf1, hm1⟩ => ?_)
    (sfWriteOptU64_preserves_frame (G := bytes filePtr bs ⋆ region slabPtr slabLen.toNat)
      (by fperm hFileBuf0) hPre)
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact ⟨h1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hsp] at h1 ⊢
  have ⟨hspNe, hultF⟩ := not_or.mp hsp
  have hultF' : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
  refine lkRtInitSpec_mono_d2 _ _ _ _ _ _
    (sf_rtInit_file_pres (filePtr := filePtr) (bs := bs) hspNe hultF' ⟨Rf1, by fperm hm1⟩ h1)
    fun () m2 ⟨h2, hFile2⟩ =>
    lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _
      (sf_addReg_file_pres (filePtr := filePtr) (bs := bs) hultF' hFile2 h2)
      fun ⟨ok, ⟨⟩⟩ m3 ⟨h3, hOk3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hok : ok = 0#64
  · rw [ite_eq_left hok] at h3 ⊢
    exact lkRtDestroySpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 hq =>
      ⟨hq, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hok] at h3 ⊢
  have hRunS : lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
      sfModeVBotSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
      (slabPtr, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m3
      (fun (rc64, ()) m4 =>
        (∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
          lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
            Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) m5) m4) ∧
        (rc64 = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds))
      (fun _ _ _ _ => False) := by
    dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h3 ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ (sf_malAb_file_pres (hOk3 hok) h3)
      fun ⟨ab, ⟨⟩⟩ mA ⟨hA, hAb⟩ => ?_
    dsimp only at hA ⊢
    by_cases hab : ab = 0#64
    · rw [ite_eq_left hab] at hA ⊢; exact ⟨hA, fun h0 => absurd h0 (by decide)⟩
    rw [ite_eq_right hab] at hA ⊢
    obtain ⟨RfA, hmFileA⟩ := hAb hab
    rcases hA with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hmA, hkB⟩
    obtain ⟨mBlkA, mRabA, huA, hdA, hBlkA, hRabA⟩ := sep_iff.mp hmA
    have hmAEq : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
        lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆ Eq mRabA) mA :=
      sep_iff.mpr ⟨mBlkA, mRabA, huA, hdA, hBlkA, rfl⟩
    refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Eq mRabA, hmAEq,
      fun mB hmB => ?_⟩
    have hmBRab : (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
        lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ Rab)
        mB := sep_mono_r (fun _ h => h ▸ hRabA) hmB
    have hFileB : ∃ RfB, (bytes filePtr bs ⋆ RfB) mB := by
      have hRep := sep_sameDom_replace
        (dom := fun k => ∃ i : Nat, i < 88 ∧ k = ab + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ hb => region_mem_iff (lkSfArenaBuf_to_region88 hb))
        (by fperm hmFileA : ((bytes filePtr bs ⋆ RfA) ⋆ region ab 88) mA) hmAEq hmB
      exact ⟨RfA ⋆ (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
        lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32),
        by fperm hRep⟩
    have hDC := (lk_sf_decode_file_contract slabPtr filePtr ab (ab + 8#64) bs).dec_sound
      hBsFit hFileB (hkB mB hmBRab)
    refine univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ hDC fun ⟨drc, ⟨⟩⟩ mC ⟨hC, hDecR⟩ => ?_
    dsimp only at hC ⊢
    by_cases hdrc : drc ≠ 0#32
    · rw [ite_eq_left hdrc] at hC ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hC fun () mD hD =>
        ⟨hD, fun h0 => absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff drc).mp h0) hdrc⟩
    rw [ite_eq_right hdrc] at hC ⊢
    obtain ⟨ds, declsPtr, ptrs, H0, F0, hPure, _, ⟨RdA, hmA'⟩, hLive0, hArr0⟩ :=
      hDecR (Classical.not_not.mp hdrc)
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)] at hC ⊢
    rcases hC with ⟨decls, nDecls, Rd, hmC, hPlain⟩
    have hdeclsEq : decls = declsPtr :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmC⟩ ⟨_, by fperm hmA'⟩
    have hnEq : nDecls = BitVec.ofNat 64 ds.length :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmC⟩ ⟨_, by fperm hmA'⟩
    subst hdeclsEq; subst hnEq
    refine ⟨decls, BitVec.ofNat 64 ds.length, Rd, hmC, ?_⟩
    have hFileOut := hFileSound ds decls ptrs H0 F0 mC _ hPure hLive0 hArr0 hPlain
    refine hFileM _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ mD ⟨hD, hResD⟩ => ?_
    refine univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ hD
      fun () mE ⟨d5, n5, Rd5, hmE, hE⟩ =>
      ⟨d5, n5, Rd5, hmE, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ hE fun () _ hF =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hF fun () mG hqG =>
          ⟨hqG, fun hrc64 =>
            ⟨ds, hPure, hResD ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩⟩⟩
  refine hRunM _ _ _ _ _ _ hRunS fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨leaked, Rl, hm4, hdest⟩, hRes4⟩ =>
    ⟨leaked, Rl, hm4, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hdest fun () m5 hq5 =>
      ⟨hq5, fun hrc0 => ?_⟩⟩
  by_cases hlk : rc = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hlk] at hrc0; exact absurd hrc0 (by decide)
  · rw [ite_eq_right hlk] at hrc0; exact hRes4 hrc0

private theorem pe_modeV_driver_core
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr mvPtr outHits : BitVec 64} {bs mvBs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {PRes : List LkDecl → Prop}
    (hMvNe : mvPtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
    (hMv8 : 8 ≤ mvBs.length) (hMvFit : mvBs.length < 2 ^ 64)
    (hMvTl : ∀ tl rest, univDecU64 mvBs = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ mvBs.length)
    (hBufs0 : (bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hMvSound : ∀ (ds : List LkDecl) (declsPtr mvA : BitVec 64) (ptrs : List (BitVec 64))
      (H6 : LkHeapMap) (F6 : Mem 64 → Prop) (mD : Mem 64) (Km : Post [i32]),
      sfDecodeFilePure bs = some ds → SfDeclsLiveIn ptrs ds H6 →
      (LkLiveHeapInvCore slabPtr H6 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F6) mD →
      lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        lkCpp0AccelHooksInitSpec
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
            S_declIn))
        (slabPtr, declsPtr, BitVec.ofNat 64 ds.length, mvA, outHits, ()) mD Km
        (fun _ _ _ _ => False) →
      lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        lkCpp0AccelHooksInitSpec
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
            S_declOut))
        (slabPtr, declsPtr, BitVec.ofNat 64 ds.length, mvA, outHits, ()) mD
        (fun (rc, ()) m' => Km (rc, ()) m' ∧ (rc = 0#32 → PRes ds)) (fun _ _ _ _ => False))
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → (∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds) ∧
          ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) := by
  refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
  let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
    lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec S_stDest S_declOut)
  let S_mv := lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
    S_stDest lkCpp0AccelHooksInitSpec S_file
  have hFileOutM : SpecMono S_file := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
    c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono hStDM hOutM)
  have hMvOutM : SpecMono S_mv := lkSfCheckFileModeVSpec_mono ro lkTcStateInitExtSpec_mono hStDM
    hFileOutM
  have hRunConjM := pe_runArenaDecodedSpec_mono_conj hMvOutM hFileOutM
  have hRunConj : (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_run_arena_decoded"
      (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
        (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel))
        (specConj (univDecodeModeVBlobSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel))
        S_mv S_file (univFreeModeVSpecSpec lkDecodeModel)
        (univFreeObjArraySpec lkDecodeModel)) := by
    have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
      unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
    have hStI := sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _)
    have hFile := sf3b_has_check_file_from_empty_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
      (rest := [lk_sf_check_decls_native, lk_sf_check_file_native, lk_sf_check_file_mode_v])
      (by decide)
    have hModeV := sf3b_has_check_file_mode_v_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
    have pL1 : ∀ {g : Sym} {a b : List Ty} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
        g ∉ lkSfIndHelperSrc_fns.map Fn.name → g ∉ sf3aPostFns.map Fn.name →
        g ∉ lkSfAdCbSrc_fns.map Fn.name → g ∉ sf3bPreRunArena.map Fn.name →
        (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreRunArena).Has g S :=
      fun h h1 h2 h3 h4 => sf3b_prefix_of_L1 deps modeV ro hL1Le h h1 h2 h3 h4
    unfold sfCanonΓ; rw [sf3bPostFns_eq_preRun]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
      lk_sf_run_arena_decoded_wp ro _ _
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 specConj_mono specConj_mono
        hMvOutM hFileOutM (univFreeModeVSpecSpec_mono lkDecodeModel)
        (univFreeObjArraySpec_mono lkDecodeModel)
        (pL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (pL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (pL1 (sfCanonΓL1_has_decode_file_conj ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        (pL1 (sfCanonΓL1_has_decode_mode_v_blob_conj ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        hModeV (by simpa [sf3bPreRunArena, sf3bPreModeV, List.append_assoc] using hFile)
        (pL1 (sfCanonΓL1_has_free_mode_v_spec_univ ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        (pL1 (sfCanonΓL1_has_free_obj_array_univ ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  refine lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunConjM lkRtDestroySpec_mono_d2
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    hRunConj
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ ?_
  dsimp only [lkSfModeVArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at hPre ⊢
  refine pe_sfWriteOptU64_mono (fun m1 ⟨h1, Rf1, hm1⟩ => ?_)
    (sfWriteOptU64_preserves_frame
      (G := bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat)
      (by fperm hBufs0) hPre)
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact ⟨h1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hsp] at h1 ⊢
  have ⟨hspNe, hultF⟩ := not_or.mp hsp
  have hultF' : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
  have hge1600 : 1600 ≤ slabLen.toNat := by
    unfold BitVec.ult at hultF'
    simp only [decide_eq_false_iff_not, Nat.not_lt,
      show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hultF'; omega
  have hsub : (slabLen - 1600#64).toNat = slabLen.toNat - 1600 := by
    rw [BitVec.toNat_sub_of_le (by change 1600 ≤ slabLen.toNat; omega)]; rfl
  let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
  refine lkRtInitSpec_mono_d2 _ _ _ _ _ _
    (sf_rtInit_frame_pres (F := bytes filePtr bs ⋆ bytes mvPtr mvBs) hspNe hultF'
      ⟨Rf1, by fperm hm1⟩ h1) fun () m2 ⟨h2, Rf2a, hm2⟩ =>
    lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _
      (sf_addReg_frame_pres (F := lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs)
        ⟨Rf2a, by rw [hsub]; dsimp only [rm0]; fperm hm2⟩ h2) fun ⟨ok, ⟨⟩⟩ m3 ⟨h3, hOk3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hok : ok = 0#64
  · rw [ite_eq_left hok] at h3 ⊢
    exact lkRtDestroySpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 hq =>
      ⟨hq, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hok] at h3 ⊢
  have hRunS : lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel))
      (specConj (univDecodeModeVBlobSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel))
      S_mv S_file (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
      (slabPtr, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m3
      (fun (rc64, ()) m4 =>
        (∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
          lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
            Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) m5) m4) ∧
        (rc64 = 0#64 → (∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds) ∧
          ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) := by
    obtain ⟨regs2, live2, Rf2, hmG3, hlv2⟩ := hOk3 hok; subst hlv2
    dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h3 ⊢
    rcases h3 with ⟨regsM, liveM, Rm, hm3M, hbrM⟩
    obtain ⟨mA0, hMh0Eq, hA0⟩ := pe_sep_tighten_r (by fperm hmG3 :
      (MultiHeapInv slabPtr regs2 AllocMap.empty ⋆
        (lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ Rf2)) m3)
    obtain ⟨mA1, hMh1Eq, hA1⟩ := pe_sep_tighten_r hm3M
    obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq; subst hAEq
    refine ⟨regs2, AllocMap.empty, Eq mA0, hMh0Eq, fun ab mA hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hmA⟩ |
      ⟨regs3, abCap, hg, habNe, hal, hge88, hcapEq, hge16, hcap16, hnwAb, hnone, hmA⟩
    · have hA0' := hbrM 0#64 mA (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ hA1) hmA⟩)
      dsimp only at hA0' ⊢; rw [ite_eq_left rfl] at hA0' ⊢
      exact ⟨hA0', fun h0 => absurd h0 (by decide)⟩
    · have hA := hbrM ab mA (Or.inr ⟨regs3, abCap, hg, habNe, hal, hge88, hcapEq, hge16, hcap16,
        hnwAb, hnone, sep_mono_r (fun _ h => h ▸ hA1) hmA⟩)
      dsimp only at hA ⊢; rw [ite_eq_right habNe] at hA ⊢
      have hmAF : (MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆ region ab abCap ⋆
          (lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ Rf2)) mA :=
        sep_mono_r (fun _ h => h ▸ hA0) hmA
      have hmCleanA := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega)
        (by rw [show 88 + (abCap - 88) = abCap by change 88 ≤ abCap at hge88; omega]; fperm hmAF)
      rcases hA with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hmA, hkB⟩
      obtain ⟨mBlkA, mRabA, huA, hdA, hBlkA, hRabA⟩ := sep_iff.mp hmA
      have hmAEq : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
          lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆ Eq mRabA) mA :=
        sep_iff.mpr ⟨mBlkA, mRabA, huA, hdA, hBlkA, rfl⟩
      refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Eq mRabA, hmAEq,
        fun mB hmB => ?_⟩
      have hmBRab : (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ Rab)
          mB := sep_mono_r (fun _ h => h ▸ hRabA) hmB
      let stClean : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
      let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32
      have hCleanB : (lkDecodeModel.inv slabPtr stClean bagEmpty ⋆ bytes filePtr bs ⋆
          cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          (mvZero ⋆ bytes mvPtr mvBs ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2)) mB := by
        have hRep := sep_sameDom_replace
          (dom := fun k => ∃ i : Nat, i < 88 ∧ k = ab + BitVec.ofNat 64 i)
          (fun _ => region_mem_iff) (fun _ hb => region_mem_iff (lkSfArenaBuf_to_region88 hb))
          (by fperm hmCleanA : (((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
            lkRtMetaMem slabPtr rm0) ⋆ region (ab + 88#64) (abCap - 88) ⋆ bytes filePtr bs ⋆
            bytes mvPtr mvBs ⋆ Rf2) ⋆ region ab 88) mA) hmAEq hmB
        have t' : (lkDecodeModel.inv slabPtr stClean bagEmpty ⋆
            (region (ab + 88#64) (abCap - 88) ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ Rf2 ⋆
             cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
             lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32))
            mB := sep_mono (P := MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              lkRtMetaMem slabPtr rm0) (fun _ h => lkDecodeInv_of_single_raw h) (by fperm hRep)
        have hSl : region (ab + 88#64) (abCap - 88) = lkDecodeModel.rawSlack ab 88 abCap := rfl
        rw [hSl] at t'; dsimp only [mvZero]; unfold FullWpDecode.sfModeVSpecMem
        unfold lkSfModeVSpecMem at t'; fperm t'
      have habOffNe : ∀ k : Nat, 1 ≤ k → k ≤ 16 → ab + BitVec.ofNat 64 k ≠ 0#64 :=
        fun k hk1 hk2 hz => by
          have hge88' : 88 ≤ abCap := hge88
          have h := congrArg BitVec.toNat hz
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      have hFileIn := hkB mB hmBRab
      refine ⟨_, fun (drc, ()) mC => drc = 0#32 →
          ∃ (st5 : DecodeSt) (ex5 : Bag) (declsPtr : BitVec 64) (dPtrs : List (BitVec 64))
            (tokD : Option Nat) (ds : List LkDecl),
            sfDecodeFilePure bs = some ds ∧ dPtrs.length = ds.length ∧ ds.length ≤ 65536 ∧
            (∀ i (hi : i < ds.length) (hi2 : i < dPtrs.length),
              lkDecodeModel.denDecl st5 (dPtrs[i]'hi2) (ds[i]'hi)) ∧
            (lkDecodeModel.inv slabPtr st5 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) ⋆
             optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
             cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆
             mvZero ⋆ bytes mvPtr mvBs ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2) mC,
        hFileIn,
        ⟨hspNe, hFileIn.2.1, habNe, habOffNe 8 (by decide) (by decide), bs, stClean,
          bagEmpty, 0#64, 0#64, _, hBsFit, rfl, hCleanB,
          fun rcE _ _ _ hrcNe _ _ h0 => absurd h0 hrcNe,
          fun st5 ex5 declsPtr dPtrs tokD ds mC _ hdec hdLen hmax hden hmC _ =>
            ⟨st5, ex5, declsPtr, dPtrs, tokD, ds,
             (univDecodeFilePure_eq_sfDecodeFilePure bs).symm.trans hdec, hdLen, hmax,
             fun i hi _ => hden i hi, by fperm hmC⟩⟩,
        fun ⟨drc, ⟨⟩⟩ mC hC hCleanC => ?_⟩
      dsimp only at hC ⊢
      by_cases hdrc : drc ≠ 0#32
      · rw [ite_eq_left hdrc] at hC ⊢
        exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hC fun () mD hD =>
          ⟨hD, fun h0 => absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff drc).mp h0) hdrc⟩
      rw [ite_eq_right hdrc, ite_eq_left hMvNe] at hC ⊢
      obtain ⟨st5, ex5, declsPtr, dPtrs, tokD, ds, hPure, hdLen, hmax, hden, hm5⟩ :=
        hCleanC (Classical.not_not.mp hdrc)
      let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
      refine ⟨_, fun (mrc, ()) mD => mrc = 0#32 →
          ∃ (mvM : UnivModeVBlob) (H6 : LkHeapMap) (F6 : Mem 64 → Prop),
            univDecodeModeVBlobPure mvBs = some mvM ∧ SfDeclsLiveIn dPtrs ds H6 ∧
            (LkLiveHeapInvCore slabPtr H6 ⋆ SfDeclsArrayMem declsPtr 0 dPtrs ⋆
             cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆ F6) mD,
        hC,
        ⟨hspNe, hMvNe, habOffNe 16 (by decide) (by decide), mvBs, st5, rts5, 0#32,
          optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
            cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆
            lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2,
          hMv8, hMvFit, hMvTl, by fperm hm5,
          fun rcE _ _ _ hrcNe _ _ h0 => absurd h0 hrcNe,
          fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM mD hp6 hmvPure _ hm6 _ => by
            have hLive6 : SfDeclsLiveIn dPtrs ds st6.1 := by
              refine ⟨hdLen, fun j p d hpj hdj => ?_⟩
              obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hdj
              obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hpj
              have hden5 := hden j hj (by omega)
              exact (hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                (pe_bagOfNzList_pos_of_mem (List.getElem_mem (by omega)) hden5.1))) hden5).2
            let R6 := bytes mvPtr mvBs ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw
              cs pins np 1#32 0#32 ⋆ univPinArrayMem pins pes ⋆
              lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ bytes filePtr bs ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2
            obtain ⟨mA6, mB6, hu6, hd6, hinv6, hmB6⟩ := sep_iff.mp (by fperm hm6 :
              (lkDecodeModel.inv slabPtr st6 _ ⋆ (optRawArray64 lkDecodeModel st5 declsPtr dPtrs
                tokD ⋆ cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆
                R6)) mD)
            obtain ⟨Fds6, hcore6⟩ := lkDecodeInv_to_liveHeapInvCore hinv6
            obtain ⟨Popt6, hmArr6, _⟩ := optRawArray64_to_array64 (by
              have h0 : ((LkLiveHeapInvCore slabPtr st6.1 ⋆ Fds6) ⋆ _) mD :=
                sep_iff.mpr ⟨mA6, mB6, hu6, hd6, hcore6, hmB6⟩
              fperm h0 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
                (LkLiveHeapInvCore slabPtr st6.1 ⋆ Fds6 ⋆ cell64 ab declsPtr ⋆
                 cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆ R6)) mD)
            have hsfArr6 := sep_mono (P := array64 declsPtr dPtrs)
              (P' := SfDeclsArrayMem declsPtr 0 dPtrs)
              (fun _ ha => ⟨by omega, by simpa using ha⟩) (by fperm hmArr6 :
                (array64 declsPtr dPtrs ⋆ (LkLiveHeapInvCore slabPtr st6.1 ⋆ cell64 ab declsPtr ⋆
                  cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆ (Popt6 ⋆ Fds6 ⋆ R6))) mD)
            exact ⟨mvM, st6.1, _, hmvPure, hLive6, by fperm hsfArr6⟩⟩,
        fun ⟨mrc, ⟨⟩⟩ mD ⟨decls, nDecls, Rd, hmD, hMvD⟩ hCleanD => ?_⟩
      refine ⟨decls, nDecls, Rd, hmD, ?_⟩
      dsimp only at hMvD ⊢
      by_cases hmrc : mrc ≠ 0#32
      · rw [ite_eq_left hmrc] at hMvD ⊢
        exact univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ hMvD fun () _ h4 =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 h5 =>
            ⟨h5, fun h0 => absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff mrc).mp h0) hmrc⟩
      rw [ite_eq_right hmrc] at hMvD ⊢
      obtain ⟨mvM, H6, F6, hmvPure, hLive6, hm6⟩ := hCleanD (Classical.not_not.mp hmrc)
      have hdeclsEq : decls = declsPtr :=
        Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmD⟩ ⟨_, by fperm hm6⟩
      have hnEq : nDecls = BitVec.ofNat 64 ds.length :=
        Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmD⟩ ⟨_, by fperm hm6⟩
      subst hdeclsEq; subst hnEq
      have hModeVOut := hMvSound ds decls (ab + 16#64) dPtrs H6 _ mD _ hPure hLive6
        (by fperm hm6) hMvD
      refine hMvOutM _ _ _ _ _ _ hModeVOut fun ⟨rc, ⟨⟩⟩ mE ⟨hE, hResE⟩ => ?_
      refine univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ hE
        fun () _ ⟨d5, n5, Rd5, hmF, hF⟩ =>
        ⟨d5, n5, Rd5, hmF, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ hF fun () _ hG =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hG fun () mH hqH =>
            ⟨hqH, fun hrc64 =>
              ⟨⟨ds, hPure, hResE ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩,
               ⟨mvM, hmvPure⟩⟩⟩⟩
  refine hRunConjM _ _ _ _ _ _ hRunS fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨leaked, Rl, hm4, hdest⟩, hRes4⟩ =>
    ⟨leaked, Rl, hm4, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hdest fun () m5 hq5 =>
      ⟨hq5, fun hrc0 => ?_⟩⟩
  by_cases hlk : rc = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hlk] at hrc0; exact absurd hrc0 (by decide)
  · rw [ite_eq_right hlk] at hrc0; exact hRes4 hrc0

public section

/-- **Top-Level 19-Rule CastB Step-Indexed Plain Arena Driver WP (`[P1-1]`):**
consumes non-vacuous `sfUnivStepStreamPolicyOk` + `SfLoopStepSoundCastBStep` directly in `sfCanonΓ`
with `Ψ := sfAdCodeSpec Γplain Γ`, `lkTcStateInitExtSpec`, `lkEnvDestroyExtSpec`, and ANY
`SpecMono S_stDest`! -/
theorem lk_sf_check_arena_native_plain_driver_castB_stepPolicy_wp
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : sfUnivStepStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundCastB8 bs))
      (fun _ _ _ _ => False) :=
  pe_plain_driver_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0
    (fun ds declsPtr _ _ _ _ _ hPure hLive hArr hPl =>
      lkSfCheckFileFromEmptySpec_castB_stepPolicy_sound_bounded_ext hPure (hStreamPol ds hPure)
        hStDM hOutM (fun eR sR => hStep eR sR declsPtr) hLive hArr hPl) hPre

/-- Full-freeing `lkTcStateDestroyExtSpec` specialization of
`lk_sf_check_arena_native_plain_driver_castB_stepPolicy_wp`! -/
theorem lk_sf_check_arena_native_plain_driver_ext_castB_stepPolicy_wp
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : sfUnivStepStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundCastB8 bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_driver_castB_stepPolicy_wp deps api hL2Sub modeV ro hL1Le hndRt
    hfl hsc lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hOutM hDeclOut hBsFit hFileBuf0 hStreamPol hStep hPre

/-- **Top-Level 19-Rule CastB Step-Indexed Mode-V Arena Driver WP (`[P1-1]`):**
consumes non-vacuous `sfUnivStepStreamPolicyOk` + `SfLoopStepSoundCastBStep` directly in `sfCanonΓ`
with `Ψ := sfAdCodeSpec Γplain Γ`, `lkTcStateInitExtSpec`, `lkEnvDestroyExtSpec`, and ANY
`SpecMono S_stDest`, delivering `SfBytesSoundCastB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs =
some mvM`! -/
theorem lk_sf_check_arena_native_modeV_driver_castB_stepPolicy_wp
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr mvPtr outHits : BitVec 64} {bs mvBs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hMvNe : mvPtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
    (hMv8 : 8 ≤ mvBs.length) (hMvFit : mvBs.length < 2 ^ 64)
    (hMvTl : ∀ tl rest, univDecU64 mvBs = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ mvBs.length)
    (hBufs0 : (bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : sfUnivStepStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  pe_modeV_driver_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0
    (fun ds declsPtr _ _ _ _ _ _ hPure hLive hArr hMv =>
      lkSfCheckFileModeVSpec_castB_stepPolicy_sound_bounded_ext hPure (hStreamPol ds hPure)
        hStDM hOutM (fun blk eR sR => hStep blk eR sR declsPtr) hLive hArr hMv) hPre

/-- Full-freeing `lkTcStateDestroyExtSpec` specialization of
`lk_sf_check_arena_native_modeV_driver_castB_stepPolicy_wp`! -/
theorem lk_sf_check_arena_native_modeV_driver_ext_castB_stepPolicy_wp
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr mvPtr outHits : BitVec 64} {bs mvBs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hMvNe : mvPtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
    (hMv8 : 8 ≤ mvBs.length) (hMvFit : mvBs.length < 2 ^ 64)
    (hMvTl : ∀ tl rest, univDecU64 mvBs = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ mvBs.length)
    (hBufs0 : (bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : sfUnivStepStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hPre : lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_driver_castB_stepPolicy_wp deps api hL2Sub modeV ro hL1Le hndRt
    hfl hsc lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0 hStreamPol hStep hPre

/-! ## 4. `[P1-1]` Non-Vacuous `sfUnivStepNativePostCastB` `hbody` Bridges & Total Safety -/

/-- **Non-Vacuous 19-Rule CastB Plain `hbody` Bridge (`sfUnivStepNativePostCastB`):**
delivers `sfUnivStepNativePostCastB CanonAxOk` directly on `lk_sf_check_arena_native.body` over
`lkSfArenaAbi slabLen`! -/
theorem lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_bridge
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
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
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
    have hDrv := lk_sf_check_arena_native_plain_driver_castB_stepPolicy_wp deps api hL2Sub modeV ro
      hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hPol (hStep slabPtr)
      (hPrePol hPol)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨_, hRes⟩
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfUnivStepNativePostCastB; rw [hget0]
    intro _ hrc0
    obtain ⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ := hRes hrc0
    exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩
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
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfUnivStepNativePostCastB; rw [hget0]
    exact fun hp _ => absurd hp hPol

/-- **Zero-`hPrePol` / Zero-`hPreNoPol` / Zero-`S_stDest` / Zero-`filePtr ≠ 0#64` Plain CastB
Step-Indexed `hbody` Bridge**: combines
`lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_bridge`
with `SF-E2b`'s `lkSfPlainArenaSpec_univ_total_safe_dom` + `lk_sf_check_arena_native_nullFile_wp`!
-/
theorem lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_total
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
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
      (fun _ _ _ _ => False) := by
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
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
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfUnivStepNativePostCastB
    rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  · exact lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_bridge deps api hL2Sub modeV ro
      hL1Le hndRt hfl hsc hSlabFit lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hOutM hDeclOut hsz hin hscr hnwi hm hStep
      (fun _ => lkSfPlainArenaSpec_univ_total_safe_dom hSlabFit hInM hsz hin hscr hnwi hm hfp0
        (fun _ _ _ _ => trivial) hEnvInit hTcInit (hSafeIn _))
      (fun _ => lkSfPlainArenaSpec_univ_total_safe_dom hSlabFit hOutM hsz hin hscr hnwi hm hfp0
        (fun _ _ _ _ => trivial) hEnvInit hTcInit (hSafeOut _))

/-- **Non-Vacuous 19-Rule CastB Mode-V `hbody` Bridge (`sfUnivStepNativePostCastB`):**
handles BOTH `mvPtr = 0#64` (Plain fallback) AND `mvPtr ≠ 0#64` (full Mode-V), AND BOTH
`sfUnivStepStreamPolicyOk` and `¬ sfUnivStepStreamPolicyOk`, genuinely delivering non-vacuous
`sfUnivStepNativePostCastB CanonAxOk`! -/
theorem lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_bridge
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
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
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
      have hDrv := lk_sf_check_arena_native_plain_driver_castB_stepPolicy_wp deps api hL2Sub modeV
        ro hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hPol
        (fun eR sR dp => hStep slabPtr 0#64 eR sR dp)
        (pe_modeVArenaSpec_to_plain_of_mvZero (hPrePol hPol))
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
      rintro ⟨rc64, ⟨⟩⟩ m' ⟨hH, hRes⟩
      obtain ⟨outs, hRO⟩ := hMkOut m' hH
      refine ⟨outs, hRO, ?_⟩; unfold sfUnivStepNativePostCastB; rw [hget0]
      intro _ hrc0
      obtain ⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ := hRes hrc0
      exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩
    · have hDrv := lk_sf_check_arena_native_modeV_driver_castB_stepPolicy_wp deps api hL2Sub modeV
        ro hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hmv0 hBsFit
        (hMv8 (by simpa using hmv0)) hMvFit (hMvTl (by simpa using hmv0)) hBufs0 hPol
        (fun blk eR sR dp => hStep slabPtr (blk + 400#64) eR sR dp) (hPrePol hPol)
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
      rintro ⟨rc64, ⟨⟩⟩ m' ⟨hH, hRes⟩
      obtain ⟨outs, hRO⟩ := hMkOut m' hH
      refine ⟨outs, hRO, ?_⟩; unfold sfUnivStepNativePostCastB; rw [hget0]
      intro _ hrc0
      obtain ⟨⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩, _⟩ := hRes hrc0
      exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩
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
    refine ⟨outs, hRO, ?_⟩; unfold sfUnivStepNativePostCastB; rw [hget0]
    exact fun hp _ => absurd hp hPol

/-- **Zero-`hPrePol` / Zero-`hPreNoPol` / Zero-`S_stDest` / Zero-`filePtr ≠ 0#64` Master Mode-V
19-Rule CastB Step-Indexed `hbody` Bridge (`sfUnivModeVArenaDomChecked` + `SF-E2b` Total Safety):**
combines `lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_bridge` with `SF-E2b`'s
`lkSfModeVArenaSpec_univ_total_safe_domSafe` (via `sfUnivModeVArenaDomChecked_eq_safe`) and
`lk_sf_check_arena_native_nullFile_wp`, delivering non-vacuous **`sfUnivStepNativePostCastB`**
with ZERO `hPrePol`, ZERO `hPreNoPol`, ZERO `S_stDest`, ZERO `filePtr ≠ 0#64`, and ZERO vacuous
stateless policy hypotheses! -/
theorem lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked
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
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  have hDomSafe : sfUnivModeVArenaDomSafe ins = true :=
    sfUnivModeVArenaDomChecked_eq_safe ▸ hDom
  obtain ⟨hsz, hMv8, hMvTl⟩ := sfUnivModeVArenaDomChecked_extract_guards hDom
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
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
    refine ⟨#[Int.toBytes 8 (0#64 : BitVec 64).toInt],
      ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (by simpa using hld), ?_⟩
    unfold sfUnivStepNativePostCastB
    rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  · exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_bridge deps api hL2Sub modeV ro
      hL1Le hndRt hfl hsc (by decide) lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hOutM hDeclOut hsz hin hscr hnwi (fun _ => hMv8) (fun _ => hMvTl) hm hStep
      (fun _ => lkSfModeVArenaSpec_univ_total_safe_domSafe hInM hDomSafe hin hscr hnwi hm hfp0
        hCb hEx (fun _ _ _ _ => trivial) hEnvInit hTcInit hMvTcInit hMvTcLoc
        hSafePlainIn hSafeMvIn)
      (fun _ => lkSfModeVArenaSpec_univ_total_safe_domSafe hOutM hDomSafe hin hscr hnwi hm hfp0
        hCb hEx (fun _ _ _ _ => trivial) hEnvInit hTcInit hMvTcInit hMvTcLoc
        hSafePlainOut hSafeMvOut)

/-- **Concrete `#[bs_kissat, mv_kissat]` 19-Rule CastB Mode-V `hbody` Bridge (`0` Domain Hyps,
`0` Policy Hyps, `0` `hPreNoPol`!)**: discharges BOTH `sfUnivModeVArenaDomChecked #[bs_kissat,
mv_kissat] = true` AND `sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat` unconditionally,
delivering `sfUnivStepNativePostCastB` AND unpacked `rets.1 = 0#64 → SfBytesSoundCastB8 bs_kissat`!
-/
theorem lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_zeroHyp
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundCastB8 bs_kissat))
      (fun _ _ _ _ => False) := by
  obtain ⟨hsz, hMv8, hMvTl⟩ :=
    sfUnivModeVArenaDomChecked_extract_guards sfUnivModeVArenaDomChecked_bs_mv_kissat
  have hWp := lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_bridge deps api hL2Sub modeV ro
    hL1Le hndRt hfl hsc (by decide) hStDM hStDXf hStD hOutM hDeclOut hsz hin hscr hnwi
    (fun _ => hMv8) (fun _ => hMvTl) hm hStep (fun _ => hPre)
    (fun hNo => absurd sfUnivStepStreamPolicyOk_bs_kissat hNo)
  refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
  rintro ⟨rc64, ⟨⟩⟩ m' ⟨outs, hRO, hPost⟩
  refine ⟨outs, hRO, hPost, fun hrc0 => ?_⟩
  have hUnp := hPost sfUnivStepStreamPolicyOk_bs_kissat hrc0
  obtain ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩ := hUnp
  exact ⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩

/-- **Crown-Jewel Concrete `#[bs_kissat, mv_kissat]` 19-Rule CastB Total-Safe Mode-V `hbody`
Theorem (`0` Domain Hyps, `0` Policy Hyps, `0` `hPrePol`/`hPreNoPol`, `0` `S_stDest`, `0`
`filePtr ≠ 0#64`, `0` `S_declOut` Total-Safety Hyps!):**
discharges domain, step-indexed 19-rule policy, `lkTcStateDestroyExtSpec`, `filePtr = 0#64`, AND
`SF-E2b` total safety simultaneously on `#[bs_kissat, mv_kissat]`! -/
theorem lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_total_zeroHyp
    {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv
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
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundCastB8 bs_kissat))
      (fun _ _ _ _ => False) := by
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
    have hli2 : inBufs.length = 2 := hli
    rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
    rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
    have hfb : fb = bs_kissat := by simpa using hgi 0 (by decide)
    have hmb : mb = mv_kissat := by simpa using hgi 1 (by decide)
    have hsb : sb = List.replicate sfSlabLen 0 := by
      simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
        hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
    have hhb : hb = List.replicate 8 0 := by
      simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
        hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
    have hfp0' : filePtr = 0#64 := by simpa using hfp0
    subst hfb; subst hmb; subst hsb; subst hhb; subst hfp0'
    have hArgs : nativeArgs [(0#64, bs_kissat), (mvPtr, mv_kissat)]
        [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)]
        (lkSfArenaAbiModeV sfSlabLen).args.toList =
        (slabPtr, BitVec.ofNat 64 sfSlabLen, 0#64, BitVec.ofNat 64 bs_kissat.length,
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
        (bytes 0#64 bs_kissat ⋆ bytes mvPtr mv_kissat ⋆
          if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide]
      dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
      rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
      rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
      have hReg : ((bytes 0#64 bs_kissat ⋆ bytes mvPtr mv_kissat) ⋆
          (region slabPtr sfSlabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
        sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
          ⟨List.replicate sfSlabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        fperm (sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes 0#64 bs_kissat ⋆ bytes mvPtr mv_kissat ⋆
            region slabPtr sfSlabLen ⋆ emp)) m0))
    have hWp := lk_sf_check_arena_native_nullFile_wp deps modeV ro hL1Le hndRt
      (inLen := BitVec.ofNat 64 bs_kissat.length) (mvPtr := mvPtr) hmNull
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
    refine ⟨#[Int.toBytes 8 (0#64 : BitVec 64).toInt],
      ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (by simpa using hld),
      fun _ h0 => absurd h0 hrcNe, fun h0 => absurd h0 hrcNe⟩
  · have hDomSafe : sfUnivModeVArenaDomSafe #[bs_kissat, mv_kissat] = true :=
      sfUnivModeVArenaDomChecked_eq_safe ▸ sfUnivModeVArenaDomChecked_bs_mv_kissat
    exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_zeroHyp deps api hL2Sub
      modeV ro hL1Le hndRt hfl hsc lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hOutM hDeclOut hin hscr hnwi hm hStep
      (lkSfModeVArenaSpec_univ_total_safe_domSafe hInM hDomSafe hin hscr hnwi hm hfp0
        hCb hEx (fun _ _ _ _ => trivial) hEnvInit hTcInit hMvTcInit hMvTcLoc
        hSafePlainIn hSafeMvIn)

end

end StepPolicyDrivers

public section

/-- **Pass-2 NativeBin (`sfCanonΓWithNb`) Lift of
`lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked`:**
lifts the full zero-`hPrePol` / zero-`hPreNoPol` 19-rule CastB step-indexed Mode-V `hbody` bridge
directly into `sfCanonΓWithNb` (where Pass-2 `L1b` dispatches BOTH `lk_sf_mode_v_cb` AND real
zero-mock `lk_sf_native_bin_cb`)! -/
theorem lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_withNb_total_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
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
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
  wpRoInd_sfCanonΓ_to_withNb deps ro bins
    (lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked deps api hL2Sub true ro
      hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hStep hEnvInit hTcInit
      hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut)

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfMvHeaderSafeBool_eq_modeVBlobHeaderSafe
#assert_std3 sfUnivModeVArenaDomChecked_eq_safe
#assert_std3 lkSfCheckDeclsHooksSpec_castB_stepPolicy_sound_bounded_ext
#assert_std3 lkSfCheckFileFromEmptySpec_castB_stepPolicy_sound_bounded_ext
#assert_std3 lkSfCheckFileModeVSpec_castB_stepPolicy_sound_bounded_ext
#assert_std3 lk_sf_check_arena_native_plain_driver_castB_stepPolicy_wp
#assert_std3 lk_sf_check_arena_native_plain_driver_ext_castB_stepPolicy_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_castB_stepPolicy_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_ext_castB_stepPolicy_wp
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_bridge
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_total
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_bridge
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_zeroHyp
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_total_zeroHyp
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_withNb_total_domChecked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
