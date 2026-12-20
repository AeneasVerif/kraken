/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7ArenaCps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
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
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CastB7 + ExtraInv` / Prefix-Guided Plain & Mode-V Arena Drivers
(`SingleFile/UnivLoopCastB7ArenaDrivers`)

Strictly architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) top-level Plain & Mode-V arena
drivers in `sfCanonΓ` (`Ψ := sfAdCodeSpec Γplain Γ`) consuming **`SfLoopStepSoundCastB7Step`** and
**`SfLoopStepSoundPrefixGuided`** and producing `SfBytesSoundCastB7Ext`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7ArenaDrivers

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
open UnivAddDeclCoreWpBase UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivSingleFileDeclLoop UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
open UnivLoopCastB7Base UnivLoopCastB7ArenaCps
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
    throwError "SingleFile.UnivLoopCastB7ArenaDrivers leaked arch imports: {arch.toList}"

private theorem ul7_sfWriteOptU64_mono {a v : BitVec 64} {m : Mem 64} {K1 K2 : Mem 64 → Prop}
    (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU64 a v m K1) : sfWriteOptU64 a v m K2 := by
  dsimp only [sfWriteOptU64] at h ⊢; by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

private theorem ul7_bagOfNzList_pos_of_mem {p : BitVec 64} {ps : List (BitVec 64)}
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

private theorem ul7_sep_tighten_r {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mR, (A ⋆ Eq mR) m ∧ B mR :=
  let ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp h; ⟨mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA, rfl⟩, hB⟩

private theorem ul7_runArenaDecodedSpec_mono_conj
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

public section

/-! ## 1. Plain & Mode-V Arena Drivers in `sfCanonΓ` -/

/-- Mode-V arena precondition with `mvPtr = 0#64` reduces directly to Plain arena precondition. -/
theorem ul7_modeVArenaSpec_to_plain_of_mvZero {ro : RoState}
    {S_stDest : Spec [i64] []} {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {slabPtr slabLen filePtr fileLen outHits : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (h : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, fileLen, 0#64, outHits, ()) m Q (fun _ _ _ _ => False)) :
    lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, fileLen, 0#64, outHits, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfModeVArenaSpec, lkSfPlainArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at h ⊢
  refine ul7_sfWriteOptU64_mono (fun m1 h1 => ?_) h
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

section CastB7ArenaDrivers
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

/-- Generic Plain arena driver core parameterized over an arbitrary stream postcondition
`PRes : List LkDecl → Prop`. -/
theorem lk_sf_check_arena_native_plain_driver_castB7_core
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
  refine ul7_sfWriteOptU64_mono (fun m1 ⟨h1, Rf1, hm1⟩ => ?_)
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

/-- Generic Mode-V arena driver core parameterized over an arbitrary stream postcondition
`PRes : List LkDecl → Prop`. -/
theorem lk_sf_check_arena_native_modeV_driver_castB7_core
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
  have hRunConjM := ul7_runArenaDecodedSpec_mono_conj hMvOutM hFileOutM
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
  refine ul7_sfWriteOptU64_mono (fun m1 ⟨h1, Rf1, hm1⟩ => ?_)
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
    obtain ⟨mA0, hMh0Eq, hA0⟩ := ul7_sep_tighten_r (by fperm hmG3 :
      (MultiHeapInv slabPtr regs2 AllocMap.empty ⋆
        (lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ Rf2)) m3)
    obtain ⟨mA1, hMh1Eq, hA1⟩ := ul7_sep_tighten_r hm3M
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
                (ul7_bagOfNzList_pos_of_mem (List.getElem_mem (by omega)) hden5.1))) hden5).2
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

/-- **Top-Level Prefix-Guided `CastB7` Plain Arena Driver WP** in `sfCanonΓ`. -/
theorem lk_sf_check_arena_native_plain_driver_castB7_prefixGuided_wp
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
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
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStep : ∀ (ds : List LkDecl), sfDecodeFilePure bs = some ds →
      ∀ (envRaw stRaw declsPtr : BitVec 64),
        SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
          (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
          S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧
          SfStreamSoundCastB7Ext (PrefixInv ds.length)))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_driver_castB7_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0
    (fun ds declsPtr _ _ _ _ _ hPure hLive hArr hPl =>
      lkSfCheckFileFromEmptySpec_castB7_prefixGuided_sound_ext hPure (hStreamPol ds hPure) hExtra0
        hStDM hOutM (fun eR sR => hStep ds hPure eR sR declsPtr) hLive hArr hPl) hPre

/-- **Top-Level Universal `CastB7 + ExtraInv` Plain Arena Driver WP** in `sfCanonΓ`. -/
theorem lk_sf_check_arena_native_plain_driver_castB7_ext_wp
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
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
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundCastB7Ext ExtraInv bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_driver_castB7_prefixGuided_wp (PrefixInv := fun _ => ExtraInv)
    deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0
    hStreamPol hExtra0
    (fun _ _ eR sR dp => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep eR sR dp)) hPre

/-- **Top-Level Prefix-Guided `CastB7` Mode-V Arena Driver WP** in `sfCanonΓ`. -/
theorem lk_sf_check_arena_native_modeV_driver_castB7_prefixGuided_wp
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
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
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStep : ∀ (ds : List LkDecl), sfDecodeFilePure bs = some ds →
      ∀ (blk envRaw stRaw declsPtr : BitVec 64),
        SfLoopStepSoundPrefixGuided CanonAxOk ds PrefixInv sfTcStateInitMem
          (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
          S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 →
          (∃ ds, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB7Ext (PrefixInv ds.length)) ∧
          ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_driver_castB7_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0
    (fun ds declsPtr _ _ _ _ _ _ hPure hLive hArr hMv =>
      lkSfCheckFileModeVSpec_castB7_prefixGuided_sound_ext hPure (hStreamPol ds hPure) hExtra0
        hStDM hOutM (fun blk eR sR => hStep ds hPure blk eR sR declsPtr) hLive hArr hMv) hPre

/-- **Top-Level Universal `CastB7 + ExtraInv` Mode-V Arena Driver WP** in `sfCanonΓ`. -/
theorem lk_sf_check_arena_native_modeV_driver_castB7_ext_wp
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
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
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
        (rc64 = 0#64 → SfBytesSoundCastB7Ext ExtraInv bs ∧
          ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_driver_castB7_prefixGuided_wp (PrefixInv := fun _ => ExtraInv)
    deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hMvNe hBsFit
    hMv8 hMvFit hMvTl hBufs0 hStreamPol hExtra0
    (fun _ _ blk eR sR dp => sfLoopStepSoundCastB7Step_to_prefixGuided (hStep blk eR sR dp)) hPre

/-- Full-freeing `lkTcStateDestroyExtSpec` Plain arena driver specialization. -/
theorem lk_sf_check_arena_native_plain_driver_ext_castB7_wp
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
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
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundCastB7Ext ExtraInv bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_driver_castB7_ext_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hOutM hDeclOut hBsFit hFileBuf0 hStreamPol hExtra0 hStep hPre

/-- Full-freeing `lkTcStateDestroyExtSpec` Mode-V arena driver specialization. -/
theorem lk_sf_check_arena_native_modeV_driver_ext_castB7_wp
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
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
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step CanonAxOk ExtraInv sfTcStateInitMem (sfScratchPad 216#64 stRaw)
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
        (rc64 = 0#64 → SfBytesSoundCastB7Ext ExtraInv bs ∧
          ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_driver_castB7_ext_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0 hStreamPol hExtra0 hStep hPre

end CastB7ArenaDrivers

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 ul7_modeVArenaSpec_to_plain_of_mvZero
#assert_std3 lk_sf_check_arena_native_plain_driver_castB7_core
#assert_std3 lk_sf_check_arena_native_modeV_driver_castB7_core
#assert_std3 lk_sf_check_arena_native_plain_driver_castB7_prefixGuided_wp
#assert_std3 lk_sf_check_arena_native_plain_driver_castB7_ext_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_castB7_prefixGuided_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_castB7_ext_wp
#assert_std3 lk_sf_check_arena_native_plain_driver_ext_castB7_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_ext_castB7_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7ArenaDrivers
