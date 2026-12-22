/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Zero-Hypothesis (`isForall = false`) Leaf Audit of the V2 `byteSemRoRel8M` Capstone Scaffold
(`Lk4fSfV2SoundCapstoneBaseTest`)

Strictly X64-isolated (`checkEnvNoArm`), leaf test (`0` `public import`s per `[M6]`), `<= std3`,
`100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `unsafe`, `0`
`maxHeartbeats`, ZERO new `structure` / `inductive` / `class` / `abbrev .*Hyp` declarations.

Exercises ALL four pillars of `Lk4fSfV2SoundCapstoneBase` via TWO compile-time `#eval`-verified
`0`-hypothesis (`isForall = false`) theorems:
1. **`lkSfV2KissatX64_v2Std3_shortSlab_spec_and_returns`**:
   executes REAL compiled `lk_sf_v2_check_single_file_std3` → `.rodata` `lk_sf_v2_builtin_mv_len`
   (`2018#64`) → `lk_sf_v2_builtin_mv_ptr` → `lk_sf_v2_check_arena_native` (zeroing `*out_hits_ptr`
   and returning `15#64` for `slabLen = 0 < 4096`) directly on the closed `1,345`-fn Option-B V2
   Kissat x86-64 NX `RoCodeImage` under `Amd64.Native.byteSemRoRel8M`, yielding BOTH `Spec` AND
   existential + universal `Returns` with `obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]`!
2. **`lkSfV2SoundCapstoneBase_zero_hyp_witness`**:
   joint `0`-hypothesis witness combining real `8 MiB` x86-64 `MR 129` (live `lkSfV2X64CanonΨ1b`,
   `lkSfV2X64_canonΓSync_has_v2_helpers` live error-code mapping, and
   `lkSfV2X64_all4_ad_in_sfV2AdCode_M0_fl128`), `MR 130`
   (`lkSfV2X64_indCanonΓ_has_ad_add_inductive_and_stages`), `v2Std3Abi` /
   `v2CheckFileModeVWithJitAbi`, `lkSfV2KissatX64_v2Std3_shortSlab_spec_and_returns`, and
   `lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M` at concrete `baseAddr = Int64.ofNat (2 ^ 63)`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2SoundCapstoneBaseTest

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel
open Env.AddDecl Env.AddDeclProofs TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open SingleFile SingleFile.Kernel SingleFile.KernelV2 SingleFile.SimpleInductV2
open SingleFile.ByteSemBridge SingleFile.FullWpCanon SingleFile.Wp SingleFile.Wp2
open SingleFile.KissatWitness SingleFile.NativeBinMulti
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundL2Lift
open SingleFile.UnivV2AccelSoundTop SingleFile.UnivV2SimpleIndSoundBase
open SingleFile.UnivV2SimpleIndSoundHelpers SingleFile.UnivV2SimpleIndSoundChecks
open SingleFile.UnivV2SimpleIndSoundCtors SingleFile.UnivV2SimpleIndSoundBuild
open SingleFile.UnivV2SimpleIndSoundRec SingleFile.UnivV2SimpleIndSoundTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2SoundCapstoneBaseTest"

attribute [local irreducible] sfCanonΓL1 lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

private def witRo : RoState where
  addr := fun _ => none
  codeAddr := fun s =>
    if s = "lk_sf_v2_ad_check" then some 0x80000100#64
    else if s = "lk_sf_v2_ad_ensure_sort" then some 0x80000140#64
    else if s = "lk_sf_v2_ad_is_prop" then some 0x80000180#64
    else if s = "lk_sf_v2_ad_is_def_eq" then some 0x800001c0#64
    else if s = "lk_sf_v2_accel_cb" then some 0x80000240#64
    else none
  mem := ∅

private theorem witRo_adOpsMatch :
    SfV2AdOpsRoMatch witRo 0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 1. Live End-to-End `slabLen = 0` `byteSemRoRel8M` Proof on `lkSfV2KissatX64Img` -/

private def adPostPre1 : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]

private def adPostEntPre : List Fn :=
  [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl,
   lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls, lk_sf_v2_check_file_from_empty,
   lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native,
   lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v,
   lk_sf_v2_run_arena_decoded]

private def adPostMid : List Fn :=
  lkSfV2Std3Src_fns ++ adPostEntPre

private def adPostPre3 : List Fn :=
  adPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len :: adPostMid

private theorem adPost_split_ok :
    lkSfV2AdPost_fns =
      adPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] ∧
    "lk_sf_v2_builtin_mv_ptr" ∉ (lk_sf_v2_builtin_mv_len :: adPostMid).map Fn.name ∧
    "lk_sf_v2_builtin_mv_len" ∉ adPostMid.map Fn.name := by
  have hRoAcc : lkSfV2NbRoAccessor_fns =
      [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
       lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] := rfl
  have hEnt : lkSfV2EntrySrc_fns =
      adPostEntPre ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := rfl
  have h1 : lkSfV2AdPost_fns =
      adPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len ::
        (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns) := by
    dsimp only [lkSfV2AdPost_fns, adPostPre1]
    rw [hRoAcc]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2 : lkSfV2AdPost_fns =
      adPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := by
    rw [h1]; dsimp only [adPostPre3, adPostMid]; rw [hEnt]
    simp only [List.append_assoc, List.cons_append]
  have hndPost : (lkSfV2AdPost_fns.map Fn.name).Nodup := by
    have hnd := lkSfV2AdLayer_names_nodup
    have hSp : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
      dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
      simp only [List.append_assoc]
    rw [hSp, List.map_append, List.nodup_append] at hnd
    exact hnd.2.1
  rw [h1, List.map_append, List.nodup_append] at hndPost
  have hndC := hndPost.2.1
  simp only [List.map_cons, List.nodup_cons] at hndC
  have hSubMid : ∀ s ∈ adPostMid.map Fn.name,
      s ∈ (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns).map Fn.name := fun s hs => by
    dsimp only [adPostMid] at hs; rw [hEnt]
    simp only [List.map_append, List.mem_append] at hs ⊢
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine ⟨h2, fun hm => hndC.1 ?_, fun hm => hndC.2.1 (hSubMid _ hm)⟩
  simp only [List.map_cons, List.mem_cons] at hm ⊢
  exact hm.elim Or.inl (fun h => Or.inr (hSubMid _ h))

private theorem loadVal_ro_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} (hcell : (cell64 p v ⋆ R) ro.mem) (hdisj : ro.mem.inter m = ∅) :
    loadVal (roLoadMem ro.mem m) i64 p = some v := by
  have h2 : ((cell64 p v ⋆ R) ⋆ Eq m) (roLoadMem ro.mem m) :=
    sep_iff.mpr ⟨ro.mem, m, rfl, hdisj, hcell, rfl⟩
  exact loadVal_cell64 (sep_cast h2 (sep_assoc _ _ _))

private theorem v2_shortSlab_arena_reads_zero {m : Mem 64}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs (v2Std3Abi 0).scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    let outPtr := (scrBufs.getD 1 (0#64, [])).1
    (outPtr ≠ 0#64 → ∃ R, (cell64 outPtr 0#64 ⋆ R) m ∧
      ArenaReadsOuts (storeMem m i64 outPtr 0#64) scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0]) ∧
    ArenaReadsOuts m scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0] := by
  rcases hscr with ⟨hlen, hget⟩
  have hlen2 : scrBufs.length = 2 := by simpa [v2Std3Abi, NativeAbi.ofArgs] using hlen
  rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
  have hb1 : b1.2 = List.replicate 8 0 := by
    simpa [v2Std3Abi, NativeAbi.ofArgs] using hget 1 (by decide)
  have hb1Eq : b1.2 = encodeU64LE 0 := by rw [hb1]; rfl
  dsimp only [arenaMem] at hm; rw [hb1Eq] at hm
  have hOutMem : (bytes b1.1 (encodeU64LE 0) ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := by
    framecalc
  have hCellEq : bytes b1.1 (encodeU64LE 0) = cell64 b1.1 0#64 := by
    dsimp only [cell64, cell, bytes, encodeU64LE]; rfl
  have hCell0 : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := hCellEq ▸ hOutMem
  have hReads0 : ArenaReadsOuts m [b0, b1] (v2Std3Abi 0).outs #[encodeU64LE 0] :=
    ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) hOutMem)
  refine ⟨fun _ => ⟨arenaMem inBufs ⋆ bytes b0.1 b0.2, hCell0, ?_⟩, hReads0⟩
  have hPost : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2))
      (storeMem m i64 b1.1 0#64) :=
    (store_cell64 0#64 hCell0).2
  exact ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) (hCellEq.symm ▸ hPost))

private theorem v2Std3_shortSlab_wp :
    v2Std3ExtractedWpSpec 0 (nativeArenaDom (v2Std3Abi 0) 4096)
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  intro ro _ _ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro _ _ _ haMv haMvL _ hRoMem
    ins _ inBufs scrBufs _ hscr _ _ m hm hdisj
  obtain ⟨hSplit2, hnotPtr, hnotLen⟩ := adPost_split_ok
  let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
    (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
  have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := by
    unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _
  have hRoCell : (cell64 mvLenPtr 2018#64 ⋆
      (bytes mvPtr mv_kissat ⋆
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆ Rro)))
      ro.mem := by
    framecalc
  have hMvLenSpec : ∀ (Q0 : Post [i64]), Q0 (2018#64, ()) m →
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) adPostPre3
        "lk_sf_v2_builtin_mv_len" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
    intro Q0 hQ0
    have hSp : adPostPre3 =
        (adPostPre1 ++ [lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: adPostMid := by
      dsimp only [adPostPre3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_len) hxPre hnotLen ?_
    exact ⟨mvLenPtr, haMvL, 2018#64, loadVal_ro_cell64 hRoCell hdisj, hQ0⟩
  have hMvPtrSpec : ∀ (Q0 : Post [i64]), Q0 (mvPtr, ()) m →
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) adPostPre3
        "lk_sf_v2_builtin_mv_ptr" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
    intro Q0 hQ0
    dsimp only [adPostPre3]
    refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_ptr) hxPre hnotPtr ?_
    exact ⟨mvPtr, haMv, hQ0⟩
  have hArenaSpec : ∀ (slabPtr filePtr fileLen : BitVec 64),
      let outPtr := (scrBufs.getD 1 (0#64, [])).1
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) (adPostPre3 ++ [lk_sf_v2_check_arena_native])
        "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64]
        (slabPtr, 0#64, filePtr, fileLen, mvPtr, outPtr, ()) m
        (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (v2Std3Abi 0).outs outs ∧
          rets.1 = 15#64 ∧ outs = #[encodeU64LE 0])
        (fun _ _ _ _ => False) := by
    intro slabPtr filePtr fileLen
    have hOut := v2_shortSlab_arena_reads_zero hscr hm
    have hSp : adPostPre3 ++ [lk_sf_v2_check_arena_native] =
        adPostPre3 ++ lk_sf_v2_check_arena_native :: [] := rfl
    rw [hSp]
    refine foldFnEnv_intro_split (f := lk_sf_v2_check_arena_native) hxPre (by simp) ?_
    unfold Func.wpRoInd lk_sf_v2_check_arena_native lk_sf_v2_check_arena_native_body
    rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
    have hAfter : ∀ m0, ArenaReadsOuts m0 scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0] →
        _J0 () m0 := by
      intro m0 h0; apply hJ0
      by_cases hsp : slabPtr = 0#64
      · subst hsp; sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
      · sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
    clear hJ0
    by_cases hoh : (scrBufs.getD 1 (0#64, [])).1 = 0#64
    · have hgo := hAfter m hOut.2; clear hAfter; rw [hoh]; sym => fsteps
    · obtain ⟨Roh, hCell, hreads⟩ := hOut.1 hoh
      have hgo := hAfter (storeMem m i64 (scrBufs.getD 1 (0#64, [])).1 0#64) hreads
      clear hAfter
      sym => fsteps
  unfold lkSfV2X64CanonΓ
  have hFin : lkSfV2AdPost_fns =
      (adPostPre3 ++ [lk_sf_v2_check_arena_native]) ++ lk_sf_v2_check_single_file_std3 :: [] := by
    rw [hSplit2]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hFin]
  refine foldFnEnv_intro_split (f := lk_sf_v2_check_single_file_std3) hxPre (by simp) ?_
  have hLenZero : BitVec.ofNat 64 (scrBufs.getD 0 (0#64, [])).2.length = 0#64 := by
    rcases hscr with ⟨hlen, hget⟩
    have hlen2 : scrBufs.length = 2 := by simpa [v2Std3Abi, NativeAbi.ofArgs] using hlen
    rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
    have hb0 : b0.2 = List.replicate 0 0 := by
      simpa [v2Std3Abi, NativeAbi.ofArgs] using hget 0 (by decide)
    simp [hb0]
  have hMvLen2 : foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro)
      (adPostPre3 ++ [lk_sf_v2_check_arena_native])
      "lk_sf_v2_builtin_mv_len" [] [i64] () m (fun r m' => r = (2018#64, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
    have hnot : "lk_sf_v2_builtin_mv_len" ∉ [lk_sf_v2_check_arena_native].map Fn.name := by decide
    rw [foldFnEnv_append _ _ hxPre, foldFnEnv_eq_of_not_mem hnot]
    exact hMvLenSpec _ ⟨rfl, rfl⟩
  have hMvPtr2 : foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro)
      (adPostPre3 ++ [lk_sf_v2_check_arena_native])
      "lk_sf_v2_builtin_mv_ptr" [] [i64] () m (fun r m' => r = (mvPtr, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
    have hnot : "lk_sf_v2_builtin_mv_ptr" ∉ [lk_sf_v2_check_arena_native].map Fn.name := by decide
    rw [foldFnEnv_append _ _ hxPre, foldFnEnv_eq_of_not_mem hnot]
    exact hMvPtrSpec _ ⟨rfl, rfl⟩
  dsimp only [v2Std3Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg]
  rw [hLenZero]
  unfold Func.wpRoInd lk_sf_v2_check_single_file_std3 lk_sf_v2_check_single_file_std3_body
  sym => fsteps; ftactic =>
    refine ⟨_, _, hMvLen2, ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨mvL, ⟨⟩⟩ m1 ⟨heqL, rfl⟩
    cases heqL
    sym => fsteps; ftactic =>
      refine ⟨_, _, hMvPtr2, ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨mvP, ⟨⟩⟩ m2 ⟨heqP, rfl⟩
      cases heqP
      sym => fsteps; ftactic =>
        refine ⟨_, _, hArenaSpec _ _ _, ?_, fun _ _ _ _ h => h.elim⟩
        intro rets m' hret
        exact hret

/-- **Zero-Hypothesis (`isForall = false`) Live End-to-End `Amd64.Native.byteSemRoRel8M` Theorem
on the Real `1,345`-Fn Option-B V2 Kissat x86-64 NX `RoCodeImage`:**
proves `Spec`, existential `Returns`, and universal `Returns → Q` for TRUE 1-input
`lk_sf_v2_check_single_file_std3` under `v2Std3Abi 0` (reading `.rodata` `mv_kissat` len `2018` +
ptr, zeroing `8 B out_hits`, and returning `15#64`). -/
theorem lkSfV2KissatX64_v2Std3_shortSlab_spec_and_returns :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (∀ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs →
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  have hspec := lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M (slabLen := 0) (maxBytes := 4096)
    (by decide) v2Std3_shortSlab_wp
  have hdom : nativeArenaDom (v2Std3Abi 0) 4096 #[[]] = true := by decide
  exact ⟨hspec, RoCodeImage.total_of_spec hspec hdom,
    fun obs hret => lkSfV2KissatX64_v2Std3_returns_sound (by decide) v2Std3_shortSlab_wp hdom hret⟩

/-! ## 2. Zero-Hypothesis (`isForall = false`) Joint Capstone Scaffold Master Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) V2 Capstone Scaffold
Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies ALL four scaffold pillars directly on real compiled `8 MiB` x86-64 certificates
(`MR 127` + `MR 129` + `MR 130` + `MR 131`)! -/
theorem lkSfV2SoundCapstoneBase_zero_hyp_witness :
    -- 1. Real compiled 8 MiB x86-64 `Sf5StageCanonDeps` + exact `M=0, fl=128` ceilings:
    (Sf5StageCanonDeps lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      lkSfV2TcX64BudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
      (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) ∧
     4096 + sfTcSoundBudgetC 0 * (128 + 1) * 1024 ≤ 3670016 ∧
     4194304 + sfTcSoundBudgetC 0 * (128 + 1) * 1024 ≤ 7864320) ∧
    -- 2. Live non-vacuous `MR 129` `lkSfV2X64CanonΨ1b` + `lkSfV2X64CanonΓSync` live error mapping
    --    + ALL 4/4 compiled V2 TC adapters in `lkSfV2X64CanonΓAd` & `lkSfV2X64AdCode`:
    (lkSfV2X64CanonΨ1b sfBotCodeSpec witRo 0x80000240#64 [i64, i64, i64, i64] [i64]
      (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅)
      (fun _ _ _ _ => False) ∧
     lkSfV2X64CanonΓSync sfBotCodeSpec witRo "lk_sf_v2_tc_err_to_ad_err" [i32] [i32]
      (0#32, ()) ∅ (fun (r, ()) m' => r = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
     lkSfV2X64CanonΓSync sfBotCodeSpec witRo "lk_sf_v2_tc_err_to_ad_err" [i32] [i32]
      (15#32, ()) ∅ (fun (r, ()) m' => r = 15#32 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
     (let Ψlive := lkSfV2X64CanonΨ1b sfBotCodeSpec witRo
      let K := kBudget 0 128 6 0 + 1
      let Γr : Env := fun g a b xs m Q _ =>
        lkTcFullRecBelow (sfTcCompiledExtEnv Ψlive) K g a b xs m Q (fun _ _ _ _ => False)
      sfV2Ad4SpecsAt (lkSfV2X64CanonΓAd sfBotCodeSpec witRo)
        (lkSfV2X64AdCode sfBotCodeSpec witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (Γr "lk_tc_check" [i64, i64, i64] [i64])
        (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (Γr "lk_tc_is_prop" [i64, i64] [i32])
        (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32]))) ∧
    -- 3. Real compiled 8 MiB x86-64 `MR 130` `lk_sf_v2_ad_add_inductive` in `lkSfV2X64IndCanonΓ`:
    (lkSfV2X64IndCanonΓ witRo).Has "lk_sf_v2_ad_add_inductive"
      (v2AdAddInductiveSpec (sfV2IndPreEnv witRo sfBotCodeSpec (sfV2IndL1L2Base witRo))) ∧
    -- 4. Exact V2 `NativeAbi`s (`v2Std3Abi`, `v2CheckFileModeVWithJitAbi`):
    ((v2Std3Abi 4096).wellFormed 1 = true ∧ (v2Std3Abi 4096).outs = #[(1, 8)] ∧
     (v2CheckFileModeVWithJitAbi 4096 0 0).wellFormed 2 = true ∧
     (v2CheckFileModeVWithJitAbi 4096 0 0).outs = #[(1, 8)]) ∧
    -- 5. Real `1,345`-fn `Amd64.Native.byteSemRoRel8M` `Spec` + existential `Returns` on
    --    `lk_sf_v2_check_single_file_std3` AND `8 MiB` `FnSpecGen` for `[i32]`
    --    `lk_sf_v2_check_file_mode_v_with_jit` at `baseAddr = 2^63`:
    (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
       lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     x64Target.FnSpecGen h (some ro)
       (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
       (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
         [i64, i64, i64, i64, i64, i64] [i32])
       (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0) := by
  have hSync := lkSfV2X64_canonΓSync_has_v2_helpers sfBotCodeSpec witRo
    (lkSfV2X64CanonΨ1b_mono sfBotCodeSpec witRo) (fun _ _ _ _ _ _ _ h => h)
  have hAd4 := lkSfV2X64_all4_ad_in_sfV2AdCode_M0_fl128 sfBotCodeSpec witRo
    (lkSfV2X64CanonΨ1b_mono sfBotCodeSpec witRo) (fun _ _ _ _ _ _ _ h => h) witRo_adOpsMatch
  have hInd := (lkSfV2X64_indCanonΓ_has_ad_add_inductive_and_stages witRo).1
  have hShort := lkSfV2KissatX64_v2Std3_shortSlab_spec_and_returns
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  refine ⟨⟨lkSfV2X64CanonDeps, lkSfV2TcX64Plain_budget_sound_fl128_ok (Nat.le_refl 128),
      lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)⟩,
    ⟨lkSfV2X64CanonΨ1b_nonvacuous_null sfBotCodeSpec witRo rfl,
     hSync.1 (0#32, ()) ∅ _ _ ⟨rfl, rfl⟩,
     hSync.1 (15#32, ()) ∅ _ _ ⟨rfl, rfl⟩,
     hAd4⟩,
    hInd,
    ⟨v2Std3Abi_wellFormed 4096, rfl, v2CheckFileModeVWithJitAbi_wellFormed 4096 0 0, rfl⟩,
    hShort.2.1,
    lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M (Int64.ofNat (2 ^ 63)) (by decide) hFit⟩

-- Compile-time zero-hypothesis (`isForall = false`) guard on BOTH headline witnesses.
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``lkSfV2KissatX64_v2Std3_shortSlab_spec_and_returns
            , ``lkSfV2SoundCapstoneBase_zero_hyp_witness ] do
    let some info := env.find? nm | throwError "missing headline theorem {nm}"
    if info.type.isForall then
      throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {info.type}"
  Lean.logInfo "Lk4fSfV2SoundCapstoneBaseTest OK: 0-hyp (isForall = false) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2KissatX64_v2Std3_shortSlab_spec_and_returns
  , ``lkSfV2SoundCapstoneBase_zero_hyp_witness ]

#assert_std3 lkSfV2KissatX64_v2Std3_shortSlab_spec_and_returns
#assert_std3 lkSfV2SoundCapstoneBase_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2SoundCapstoneBaseTest
