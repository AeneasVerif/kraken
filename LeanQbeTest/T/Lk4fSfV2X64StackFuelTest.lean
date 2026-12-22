/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2X64StackFuelApi
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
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
# X64 SingleFile V2 Real `8 MiB` Stack-Decoupled Arbitrary-Fuel Leaf Test
(`Lk4fSfV2X64StackFuelTest`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s per
`[M6]`), `<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, ZERO new open hypothesis `structure`/`inductive`/`class`/`abbrev .*Hyp`
declarations, and compile-time `#eval` MetaM guard verifying `isForall = false` on ALL exported
headline theorems.

Exports:
1. `lkSfV2KissatX64_v2Std3_stackFuel_shortSlab_spec_and_returns` (`isForall = false`): live
   `Amd64.Native.byteSemRoRel8M` `Spec` + existential `Returns` + universal `Returns → Q` on real
   `1,345`-fn `lkSfV2KissatX64Img` (`lk_sf_v2_check_single_file_std3`, `v2Std3Abi 0`) routed
   directly through `lkSfV2KissatX64_v2Std3_stackFuel_byteSemRoRel8M`.
2. `lkSfV2X64StackFuel_zero_hyp_witness` (`isForall = false`): zero-hypothesis witness proving:
   - exact tight `8 MiB` stack-decoupled arithmetic bounds & strict tightness on BOTH real compiled
     x86-64 TC certs (`lkSfV2TcX64PlainBudgetApi`: `4096 / 1024 / 3670016` and
     `lkSfV2TcX64BudgetApi`: `4194304 / 1024 / 7864320`), plus old fuel-coupled impossibility at
     `fl = 65536` and `fl = 2^64 - 1`;
   - concrete non-vacuous instantiation of BOTH `fl = 65536` AND `fl = 2^64 - 1` on BOTH real
     compiled `8 MiB` x86-64 TC certs (`lkSfV2TcX64SccCert` at `(rdCap = 64, ndCap = 237)` and
     `lkSfV2TcX64PlainSccCert` at exact saturating `(rdCap = 137, ndCap = 0)`) with BOTH
     `[bvSolveVerifiedBin]` and `6`-solver `multi6VerifiedBins`, plus live `lk_env_is_quot_init`
     and `lk_sf_tc_err_to_ad_err` execution, under the exact `sfTcStackExt` preconditions
     (`sfTcGuardMem` framing, `.mdata` depth `M = 0`, vector-buffer disjointness, `noEta` /
     `lk_induct_val_has_eta = 0#32`) and runtime stack guards (`maxRd.toNat - rd.toNat ≤ rdCap`,
     `sfTcNatDepthRem nd ≤ ndCap`);
   - direct connection to real `1,345`-fn `lkSfV2KissatX64Img` on `Amd64.Native.byteSemRoRel8M`
     AND `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` paired with
     stack-decoupled arbitrary-fuel `7/7` `lk_tc_*` CIC soundness in `lkSfV2X64CanonΓ ro`
     (explicitly preserving `sfTcStackExt` / `noEta` / `ndCap` preconditions 1:1)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2X64StackFuelTest

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.LeanKernel
open Env.AddDecl Env.AddDeclProofs Spec Spec.Model Spec.ModelCast Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic TypeChecker.EngineWpState
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2 SingleFile.Wp
open SingleFile.Wp2 SingleFile.ByteSemBridge SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.NativeBinMulti SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivAddDeclIndWp SingleFile.UnivTcEnvBridgeBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2
open SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivTcStackFuelSoundBase SingleFile.UnivTcStackFuelSoundTop
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundL2Lift
open SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileSoundCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2X64StackFuelApi
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64StackFuelTest"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ
  lkSfV2X64StackΓ2 lkSfV2X64StackΓWithNb lkSfV2X64PlainStackΓ2 lkSfV2X64PlainStackΓWithNb
  lkSfV2TcX64SccCert lkSfV2TcX64PlainSccCert

private def witRo : RoState where
  addr := fun _ => none
  codeAddr := fun s =>
    if s = "lk_sf_ad_check" then some 0x80000100#64
    else if s = "lk_sf_ad_ensure_sort" then some 0x80000140#64
    else if s = "lk_sf_ad_is_prop" then some 0x80000180#64
    else if s = "lk_sf_ad_is_def_eq" then some 0x800001c0#64
    else if s = "lk_sf_ad_add_inductive" then some 0x80000200#64
    else none
  mem := ∅

private theorem witRo_adOpsMatch :
    SfAdOpsRoMatch witRo 0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64 0x80000200#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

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

/-- **Zero-Hypothesis (`isForall = false`) Live `Amd64.Native.byteSemRoRel8M` Theorem on Real
`1,345`-Fn `lkSfV2KissatX64Img` Routed Through `lkSfV2KissatX64_v2Std3_stackFuel_byteSemRoRel8M`:**
proves `Spec`, existential `Returns`, and universal `Returns → Q` for
`lk_sf_v2_check_single_file_std3` under `v2Std3Abi 0` (reading `.rodata` `mv_kissat` len `2018` +
ptr, zeroing `8 B out_hits`, and returning `15#64`). -/
theorem lkSfV2KissatX64_v2Std3_stackFuel_shortSlab_spec_and_returns :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (∀ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs →
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  have hPair := lkSfV2KissatX64_v2Std3_stackFuel_byteSemRoRel8M (slabLen := 0) (maxBytes := 4096)
    (Q := fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) (by decide)
    (fun ro hconf hAddrs _ => v2Std3_shortSlab_wp ro hconf hAddrs)
  have hdom : nativeArenaDom (v2Std3Abi 0) 4096 #[[]] = true := by decide
  exact ⟨hPair.1, RoCodeImage.total_of_spec hPair.1 hdom, fun _ hret => hPair.2 _ _ hdom hret⟩

/-- **Zero-Hypothesis (`isForall = false`) Master Witness (`lkSfV2X64StackFuel_zero_hyp_witness`):**
1. Concretely proves the exact tight `8 MiB` stack-decoupled arithmetic bounds & fuel-coupled
   separation on BOTH real compiled x86-64 TC certs (`lkSfV2TcX64PlainBudgetApi`: `4096 / 1024 /
   3670016` and `lkSfV2TcX64BudgetApi`: `4194304 / 1024 / 7864320`).
2. Concretely instantiates BOTH `fl = 65536` AND `fl = 2^64 - 1` on BOTH real compiled `8 MiB`
   x86-64 TC certs (`lkSfV2TcX64SccCert` at `(rdCap = 64, ndCap = 237)` and
   `lkSfV2TcX64PlainSccCert` at exact saturating `(rdCap = 137, ndCap = 0)`) across BOTH
   `[bvSolveVerifiedBin]` and `6`-solver `multi6VerifiedBins`, plus live `lk_env_is_quot_init`
   and `lk_sf_tc_err_to_ad_err` execution, under the exact `sfTcStackExt` preconditions
   (`sfTcGuardMem` framing, `.mdata` depth `M = 0`, vector-buffer disjointness, `noEta` /
   `lk_induct_val_has_eta = 0#32`) and runtime stack guards (`maxRd.toNat - rd.toNat ≤ rdCap`,
   `sfTcNatDepthRem nd ≤ ndCap`)!
3. Connects directly to real `1,345`-fn `lkSfV2KissatX64Img` on `Amd64.Native.byteSemRoRel8M` AND
   `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` paired directly
   with stack-decoupled arbitrary-fuel `7/7` `lk_tc_*` CIC soundness in `lkSfV2X64CanonΓ ro`
   (preserving `sfTcStackExt` / `noEta` / `ndCap` preconditions 1:1)! -/
theorem lkSfV2X64StackFuel_zero_hyp_witness :
    let mEnv : Mem 64 := ([1, 0, 0, 0] : List UInt8).At (0x40000#64 + 32#64)
    let Γmv65k := sfStackBelowSpec 0x60000#64 64 237 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 65536 6 0 + 1)
    let ΓmvU64 := sfStackBelowSpec 0x60000#64 64 237 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 (2 ^ 64 - 1) 6 0 + 1)
    let Γpl65k := sfStackBelowSpec 0x60000#64 137 0 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 65536 6 0 + 1)
    let ΓplU64 := sfStackBelowSpec 0x60000#64 137 0 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 (2 ^ 64 - 1) 6 0 + 1)
    -- 1. Exact tight 8 MiB arithmetic bounds & old fuel-coupled impossibility on BOTH certs:
    ((4096 + (sfTcNonRecDepth + kStackBudget 0 64 237 6 0) * 1024 = 3667968 ∧
      3670016 < 4096 + (sfTcNonRecDepth + kStackBudget 0 64 238 6 0) * 1024 ∧
      4096 + (sfTcNonRecDepth + kStackBudget 0 137 0 6 0) * 1024 = 3670016 ∧
      3670016 < 4096 + (sfTcNonRecDepth + kStackBudget 0 138 0 6 0) * 1024 ∧
      8388608 < 4096 + sfTcSoundBudgetC 0 * (65536 + 1) * 1024) ∧
     (4194304 + (sfTcNonRecDepth + kStackBudget 0 64 237 6 0) * 1024 = 7858176 ∧
      7864320 < 4194304 + (sfTcNonRecDepth + kStackBudget 0 64 238 6 0) * 1024 ∧
      4194304 + (sfTcNonRecDepth + kStackBudget 0 137 0 6 0) * 1024 = 7860224 ∧
      7864320 < 4194304 + (sfTcNonRecDepth + kStackBudget 0 138 0 6 0) * 1024 ∧
      7864320 ≤ 8388608 ∧
      8388608 < 4194304 + sfTcSoundBudgetC 0 * (65536 + 1) * 1024 ∧
      8388608 < 4194304 + sfTcSoundBudgetC 0 * ((2 ^ 64 - 1) + 1) * 1024)) ∧
    -- 2. Live non-vacuous compiled Layer-2 `semAt` + `lk_sf_tc_err_to_ad_err`:
    (semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (sfCanonΓ1b lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
          (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) true witRo)
        (4194304 + sfTcNonRecDepth * 1024) lkSfV2TcX64SccCert.chunks
        "lk_env_is_quot_init" [i64] [i32] (0x40000#64, ()) mEnv
        (fun (r, ()) m' => r = 1#32 ∧ m' = mEnv) (fun _ _ _ _ => False) ∧
     sfCanonΓ3aPre lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
        (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) true witRo
        "lk_sf_tc_err_to_ad_err" [i32] [i32] (14#32, ()) ∅
        (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    -- 3. Mode-V real compiled `lkSfV2TcX64SccCert` at `(64, 237)` for BOTH `fl = 65536` AND
    --    `fl = 2^64 - 1` across BOTH `[bvSolveVerifiedBin]` and `6`-solver `multi6VerifiedBins`:
    (sfAd4SpecsAt (lkSfV2X64StackΓWithNb [bvSolveVerifiedBin] witRo)
        (lkSfV2X64StackAdCodeWithNb [bvSolveVerifiedBin] witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (Γmv65k "lk_tc_check" [i64, i64, i64] [i64])
        (Γmv65k "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (Γmv65k "lk_tc_is_prop" [i64, i64] [i32])
        (Γmv65k "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
     sfAd4SpecsAt (lkSfV2X64StackΓWithNb [bvSolveVerifiedBin] witRo)
        (lkSfV2X64StackAdCodeWithNb [bvSolveVerifiedBin] witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (ΓmvU64 "lk_tc_check" [i64, i64, i64] [i64])
        (ΓmvU64 "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (ΓmvU64 "lk_tc_is_prop" [i64, i64] [i32])
        (ΓmvU64 "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
     sfAd4SpecsAt (lkSfV2X64StackΓWithNb multi6VerifiedBins witRo)
        (lkSfV2X64StackAdCodeWithNb multi6VerifiedBins witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (Γmv65k "lk_tc_check" [i64, i64, i64] [i64])
        (Γmv65k "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (Γmv65k "lk_tc_is_prop" [i64, i64] [i32])
        (Γmv65k "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
     sfAd4SpecsAt (lkSfV2X64StackΓWithNb multi6VerifiedBins witRo)
        (lkSfV2X64StackAdCodeWithNb multi6VerifiedBins witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (ΓmvU64 "lk_tc_check" [i64, i64, i64] [i64])
        (ΓmvU64 "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (ΓmvU64 "lk_tc_is_prop" [i64, i64] [i32])
        (ΓmvU64 "lk_tc_is_def_eq" [i64, i64, i64] [i32])) ∧
    -- 4. Pass-1 Plain real compiled `lkSfV2TcX64PlainSccCert` at exact saturating `(137, 0)`
    --    for BOTH `fl = 65536` AND `fl = 2^64 - 1` across BOTH `[bvSolveVerifiedBin]` and
    --    `multi6VerifiedBins`:
    (sfAd4SpecsAt (lkSfV2X64PlainStackΓWithNb [bvSolveVerifiedBin] witRo)
        (lkSfV2X64PlainStackAdCodeWithNb [bvSolveVerifiedBin] witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (Γpl65k "lk_tc_check" [i64, i64, i64] [i64])
        (Γpl65k "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (Γpl65k "lk_tc_is_prop" [i64, i64] [i32])
        (Γpl65k "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
     sfAd4SpecsAt (lkSfV2X64PlainStackΓWithNb [bvSolveVerifiedBin] witRo)
        (lkSfV2X64PlainStackAdCodeWithNb [bvSolveVerifiedBin] witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (ΓplU64 "lk_tc_check" [i64, i64, i64] [i64])
        (ΓplU64 "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (ΓplU64 "lk_tc_is_prop" [i64, i64] [i32])
        (ΓplU64 "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
     sfAd4SpecsAt (lkSfV2X64PlainStackΓWithNb multi6VerifiedBins witRo)
        (lkSfV2X64PlainStackAdCodeWithNb multi6VerifiedBins witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (Γpl65k "lk_tc_check" [i64, i64, i64] [i64])
        (Γpl65k "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (Γpl65k "lk_tc_is_prop" [i64, i64] [i32])
        (Γpl65k "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
     sfAd4SpecsAt (lkSfV2X64PlainStackΓWithNb multi6VerifiedBins witRo)
        (lkSfV2X64PlainStackAdCodeWithNb multi6VerifiedBins witRo)
        0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
        (ΓplU64 "lk_tc_check" [i64, i64, i64] [i64])
        (ΓplU64 "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        (ΓplU64 "lk_tc_is_prop" [i64, i64] [i32])
        (ΓplU64 "lk_tc_is_def_eq" [i64, i64, i64] [i32])) ∧
    -- 5. Direct connection to real `1,345`-fn `lkSfV2KissatX64Img` on
    --    `Amd64.Native.byteSemRoRel8M` AND `8 MiB` `FnSpecGen` for `[i32]`
    --    `lk_sf_v2_check_file_mode_v_with_jit` at `baseAddr = 2^63`:
    (lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
        (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
        (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
     (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
        obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])) ∧
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
       lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     x64Target.FnSpecGen h (some ro)
       (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
       (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
         [i64, i64, i64, i64, i64, i64] [i32])
       (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 ∧
     (∀ {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
       {Ψ : CodeSpecEnv},
       (∀ p as bs, SpecMono (Ψ p as bs)) →
       CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
       ∀ rdCap ndCap, (∀ e, mdOf e ≤ M) →
       4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320 →
       TcCastMeta InBound bud env oc lkenv →
       TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
         (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
       TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
         (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
       TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
         (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
       ∀ fl : Nat,
         sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
           (lkSfV2X64CanonΓ ro))) := by
  let mEnv : Mem 64 := ([1, 0, 0, 0] : List UInt8).At (0x40000#64 + 32#64)
  have hΨM : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hΨLe : CodeSpecLe sfBotCodeSpec (lkSfV2X64StackΨ1b witRo) := fun _ _ _ _ _ _ _ h => h.elim
  have hPl := lkSfV2TcX64Plain_stackBudget_tight_8MiB
  have hMv := lkSfV2TcX64_stackBudget_tight_8MiB
  have hBmv := lkSfV2TcX64_stackBudget_rd64_nd237 (Nat.le_refl 64) (Nat.le_refl 237)
  have hBpl := lkSfV2TcX64Plain_stackBudget_rd137_nd0 (Nat.le_refl 137)
  have hSubMv : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64BudgetMod.toModule.fns := by
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    intro f hf
    rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
    obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
      (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
    have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
        a.name = b.name → a = b := by
      intro fs hnd; induction fs with
      | nil => exact fun ha => nomatch ha
      | cons _ _ ih =>
        rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
        · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
        · exact ih hnd.2 ha' hb' hnm
    exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg
  have hQI : semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
      (sfCanonΓ1b lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) true witRo)
      (4194304 + sfTcNonRecDepth * 1024) lkSfV2TcX64SccCert.chunks
      "lk_env_is_quot_init" [i64] [i32] (0x40000#64, ()) mEnv
      (fun (r, ()) m' => r = 1#32 ∧ m' = mEnv) (fun _ _ _ _ => False) := by
    have hL := sfTcCompiledExtEnv_115_le_semAt lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi hSubMv
      true witRo (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe (by decide)
      (ex := Extern.mk "lk_env_is_quot_init" [i64] [i32])
      (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (xs := (0x40000#64, ())) (m := mEnv) (Q := fun (r, ()) m' => r = 1#32 ∧ m' = mEnv)
      (X1 := fun _ _ _ _ => False) (X2 := fun _ _ _ _ => False)
    refine hL ?_
    dsimp only [sfTcCompiledExtEnv]; rw [ite_eq_left rfl]; refine ⟨rfl, rfl, ?_⟩
    dsimp only [Wp.lkSfEnvIsQuotInitSpec]
    rw [ite_eq_right (by decide : (0x40000#64 : BitVec 64) ≠ 0#64)]
    exact ⟨1#32, Std.ExtHashMap.emp, by rw [Std.ExtHashMap.sep_emp]; rfl, ⟨by decide, rfl⟩⟩
  have hErr : sfCanonΓ3aPre lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      lkSfV2TcX64BudgetMod.toModule (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
      (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) true witRo
      "lk_sf_tc_err_to_ad_err" [i32] [i32] (14#32, ()) ∅
      (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False) :=
    (sfCanonΓ3aPre_has_cb_alloc_free lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi hSubMv true witRo
      (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe (by decide)).1 (14#32, ()) ∅ _ _ ⟨by decide, rfl⟩
  have hShort := lkSfV2KissatX64_v2Std3_stackFuel_shortSlab_spec_and_returns
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    rw [hsz, h2]
    exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlit (2 ^ 63)) (by decide)
  have hModeV := lkSfV2KissatX64_modeVWithJit_stackFuel_fnSpecGen_8M
    (Int64.ofNat (2 ^ 63)) (by decide) hFit
  exact ⟨⟨⟨hPl.1, hPl.2.2.2.1, hPl.2.2.2.2.1, hPl.2.2.2.2.2.1, hPl.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hMv.1, hMv.2.2.2.1, hMv.2.2.2.2.1, hMv.2.2.2.2.2.1, hMv.2.2.1,
       hMv.2.2.2.2.2.2.2.2.2.1, hMv.2.2.2.2.2.2.2.2.2.2⟩⟩,
    ⟨hQI, hErr⟩,
    ⟨lkSfV2X64_stackFuel_all4_ad_in_withNb [bvSolveVerifiedBin] witRo hΨM hΨLe 0x60000#64 0 64
        237 65536 (fun _ => 0) (fun _ => Nat.le_refl 0) hBmv witRo_adOpsMatch,
     lkSfV2X64_stackFuel_all4_ad_in_withNb [bvSolveVerifiedBin] witRo hΨM hΨLe 0x60000#64 0 64
        237 (2 ^ 64 - 1) (fun _ => 0) (fun _ => Nat.le_refl 0) hBmv witRo_adOpsMatch,
     lkSfV2X64_stackFuel_all4_ad_in_withNb multi6VerifiedBins witRo hΨM hΨLe 0x60000#64 0 64
        237 65536 (fun _ => 0) (fun _ => Nat.le_refl 0) hBmv witRo_adOpsMatch,
     lkSfV2X64_stackFuel_all4_ad_in_withNb multi6VerifiedBins witRo hΨM hΨLe 0x60000#64 0 64
        237 (2 ^ 64 - 1) (fun _ => 0) (fun _ => Nat.le_refl 0) hBmv witRo_adOpsMatch⟩,
    ⟨lkSfV2X64Plain_stackFuel_all4_ad_in_withNb [bvSolveVerifiedBin] witRo hΨM hΨLe 0x60000#64 0
        137 0 65536 (fun _ => 0) (fun _ => Nat.le_refl 0) hBpl witRo_adOpsMatch,
     lkSfV2X64Plain_stackFuel_all4_ad_in_withNb [bvSolveVerifiedBin] witRo hΨM hΨLe 0x60000#64 0
        137 0 (2 ^ 64 - 1) (fun _ => 0) (fun _ => Nat.le_refl 0) hBpl witRo_adOpsMatch,
     lkSfV2X64Plain_stackFuel_all4_ad_in_withNb multi6VerifiedBins witRo hΨM hΨLe 0x60000#64 0
        137 0 65536 (fun _ => 0) (fun _ => Nat.le_refl 0) hBpl witRo_adOpsMatch,
     lkSfV2X64Plain_stackFuel_all4_ad_in_withNb multi6VerifiedBins witRo hΨM hΨLe 0x60000#64 0
        137 0 (2 ^ 64 - 1) (fun _ => 0) (fun _ => Nat.le_refl 0) hBpl witRo_adOpsMatch⟩,
    ⟨hShort.1, hShort.2.1⟩, hModeV⟩

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``lkSfV2KissatX64_v2Std3_stackFuel_shortSlab_spec_and_returns
            , ``lkSfV2X64StackFuel_zero_hyp_witness ] do
    let some info := env.find? nm | throwError "missing headline theorem {nm}"
    if info.type.isForall then
      throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {info.type}"
  Lean.logInfo "Lk4fSfV2X64StackFuelTest OK: 0-hyp (isForall = false) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2KissatX64_v2Std3_stackFuel_shortSlab_spec_and_returns
  , ``lkSfV2X64StackFuel_zero_hyp_witness ]

#assert_std3 lkSfV2KissatX64_v2Std3_stackFuel_shortSlab_spec_and_returns
#assert_std3 lkSfV2X64StackFuel_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2X64StackFuelTest
