/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness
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
# Zero-Hypothesis (`isForall = false`) X64 Live AccelPlug Capstone Leaf Test
(`Lk4fSfV2AccelPlugX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), `[M6]` leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, ZERO new open hypothesis
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations, and compile-time `MetaM` guard
verifying BOTH raw `ci.type.isForall = false` AND `(← Lean.Meta.whnf ci.type).isForall = false` on
ALL exported headline witnesses.

Exports:
1. **`lkSfV2KissatX64_v2Std3_accelPlug_shortSlab_spec_and_returns`** (`isForall = false`):
   live `Amd64.Native.byteSemRoRel8M` `Spec`, non-vacuity (`¬ Spec ... (fun _ _ => False)`),
   existential `Returns`, and universal `Returns → Q` on real compiled `1,345`-fn `670 KB`
   `lkSfV2KissatX64Img` (`lk_sf_v2_check_single_file_std3`, `v2Std3Abi 0`) routed directly through
   `lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M`.
2. **`lkSfV2X64_tcSccCert_v2Plug_live_zero_hyp`** (`isForall = false`):
   concrete finite-`Mem 64` habitability witness (**ZERO `hCbMiss`**, **ZERO `hNb5Safe`**,
   `hooks = 0x60000#64 ≠ 0#64`, `pAccelCb = 0x80000100#64 ≠ 0#64`) firing:
   - ALL `7` MR 128 TC entries directly in real compiled `8 MiB` x86-64
     `lkSfV2TcX64SccCert.sem (sfMpzBoundLeCompiledEnv witPlugPsi)`,
   - ALL `4` V2 TC adapters directly in real compiled `8 MiB` x86-64
     `sfV2AdTcEnv witPlugRo witPlugPsi (fun G => lkSfV2TcX64SccCert.sem G)
       (sfMpzBoundLeCompiledEnv witPlugPsi)`, AND
   - direct live 32-fn `lk_sf_v2_accel_cb` in
     `sfV2AccelCbEnv witPlugRo witPlugPsiBase lkSfV2X64PlugCbBaseΓ` (routing internal
     `lk_tc_check` & `lk_tc_is_def_eq` directly to real compiled `lkSfV2TcX64SccCert.sem`!).
3. **`lkSfV2AccelPlugX64_zero_hyp_witness`** (`isForall = false` raw & `Meta.whnf`):
   joint `0`-hypothesis witness simultaneously uniting on `Amd64.Native.byteSemRoRel8M`:
   - real compiled `1,345`-fn `670 KB` `lkSfV2KissatX64Img_built` + `.data.rel.ro`/`.rodata`
     extraction (`lk_sf_native_bin_table` + `mv_kissat` `2,018 B`) at `baseAddr = 2^63`,
   - unconditional `lkSfV2X64_bvSolve_alignedSlabIndep` + `MR 105`
     `bvSolve_kissatUnsat_alignedSlabIndep_20`,
   - MR 172 live hit/miss 32-fn `lk_sf_v2_accel_cb` total memory safety (`XPost := False`, `0`
     leaks, ZERO `hNb5Safe`, ZERO `hCbMiss`) on real `lkSfV2TcX64BudgetApi` &
     `lkSfV2TcX64SccCert.sem` (all 7 TC entries + all 4 V2 adapters + 32-fn callback +
     `sfV2AccelTcPlug_zero_hyp_witness`),
   - live `Amd64.Native.byteSemRoRel8M` `Spec` + genuine non-vacuity (`¬ Spec ... False`) +
     existential & universal `Returns` on `lkSfV2KissatX64Img`,
   - `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` + dynamic
     12-pin adapters + live `lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode` via
     `lkSfV2KissatX64_modeVWithJit_accelPlug_pinDyn_fnSpecGen_8M`,
   - closed SysV x86-64 `JitWpX64` Tier-3 Mode-V coupling
     `lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64`, AND
   - MR 170 / MR 163 dynamic 12-pin soundness (`lkSfV2X64CanonΨ1b` & `lkSfV2AccelCodeSpec`
     null-miss, all `4/4` `lk_sf_v2_ad_*` in `lkSfV2X64CanonΓ`, and
     `UnivV2PinDynWitness.nv_univV2PinDyn_zero_hyp`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2AccelPlugX64Test

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.AddDecl Env.AddDeclProofs
open Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Accel.JitWpX64 Accel.Qbe3WpKernelSound
open SingleFile SingleFile.Kernel SingleFile.KernelV2 SingleFile.SimpleInductV2
open SingleFile.ByteSemBridge SingleFile.ConcreteWitnesses SingleFile.FullWpCanon
open SingleFile.Wp SingleFile.Wp2
open SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinMulti
open SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivNativeBinSlabIndepBitblast SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov)
open SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open SingleFile.UnivTcCicUnifiedWpWitness (sfuWitRt sfuWitSt sfuWitEnvP)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1)
open SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open SingleFile.UnivTcTotalTermBase (MsStep)
open SingleFile.UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx)
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open SingleFile.UnivTcBudgetStepMemSafeWitness
  (sfBudgetWitSemStep sfBudgetWitSemAt sfBudgetWitSemL2 sfBudgetWitM0PlainMaxB)
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundL2Lift
open SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2KissatPosWitNb5Env SingleFile.UnivV2KissatPosWitNb5
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinDynTop SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinDynWitness
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (SfV2AdPreInv sfV2AdMkCfg)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcSafeWitness (witV2MvBlob)
open SingleFile.UnivV2AccelTcPlugBridge (SfV2AccelPlugExtInv)
open SingleFile.UnivV2AccelTcPlugTop
open SingleFile.UnivV2AccelTcPlugWitness
  (witPlugRo witPlugPsiBase witPlugCbBaseΓ witPlugPsi sfV2AccelTcPlug_zero_hyp_witness)
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2AccelPlugX64Test"

attribute [local irreducible] sfCanonΓL1 kBudget
  sfBudgetWitSemStep sfBudgetWitSemAt sfBudgetWitSemL2
  lkSfV2TcX64SccCert lkSfV2TcX64PlainSccCert
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

private def apWitRo : RoState where
  addr := fun _ => none
  codeAddr := fun s =>
    if s = "lk_sf_v2_ad_check" then some 0x80000100#64
    else if s = "lk_sf_v2_ad_ensure_sort" then some 0x80000140#64
    else if s = "lk_sf_v2_ad_is_prop" then some 0x80000180#64
    else if s = "lk_sf_v2_ad_is_def_eq" then some 0x800001c0#64
    else if s = "lk_sf_v2_accel_cb" then some 0x80000240#64
    else none
  mem := ∅

private theorem apWitRo_adOpsMatch :
    SfV2AdOpsRoMatch apWitRo 0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 1. Live `Amd64.Native.byteSemRoRel8M` Proof Routed Through `accelPlug_pinDyn` -/

private def apAdPostPre1 : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]

private def apAdPostEntPre : List Fn :=
  [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl,
   lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls, lk_sf_v2_check_file_from_empty,
   lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native,
   lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v,
   lk_sf_v2_run_arena_decoded]

private def apAdPostMid : List Fn :=
  lkSfV2Std3Src_fns ++ apAdPostEntPre

private def apAdPostPre3 : List Fn :=
  apAdPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len :: apAdPostMid

private theorem apAdPost_split_ok :
    lkSfV2AdPost_fns =
      apAdPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] ∧
    "lk_sf_v2_builtin_mv_ptr" ∉ (lk_sf_v2_builtin_mv_len :: apAdPostMid).map Fn.name ∧
    "lk_sf_v2_builtin_mv_len" ∉ apAdPostMid.map Fn.name := by
  have hRoAcc : lkSfV2NbRoAccessor_fns =
      [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
       lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] := rfl
  have hEnt : lkSfV2EntrySrc_fns =
      apAdPostEntPre ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := rfl
  have h1 : lkSfV2AdPost_fns =
      apAdPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len ::
        (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns) := by
    dsimp only [lkSfV2AdPost_fns, apAdPostPre1]
    rw [hRoAcc]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2 : lkSfV2AdPost_fns =
      apAdPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := by
    rw [h1]; dsimp only [apAdPostPre3, apAdPostMid]; rw [hEnt]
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
  have hSubMid : ∀ s ∈ apAdPostMid.map Fn.name,
      s ∈ (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns).map Fn.name := fun s hs => by
    dsimp only [apAdPostMid] at hs; rw [hEnt]
    simp only [List.map_append, List.mem_append] at hs ⊢
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine ⟨h2, fun hm => hndC.1 ?_, fun hm => hndC.2.1 (hSubMid _ hm)⟩
  simp only [List.map_cons, List.mem_cons] at hm ⊢
  exact hm.elim Or.inl (fun h => Or.inr (hSubMid _ h))

private theorem apLoadVal_ro_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} (hcell : (cell64 p v ⋆ R) ro.mem) (hdisj : ro.mem.inter m = ∅) :
    loadVal (roLoadMem ro.mem m) i64 p = some v := by
  have h2 : ((cell64 p v ⋆ R) ⋆ Eq m) (roLoadMem ro.mem m) :=
    sep_iff.mpr ⟨ro.mem, m, rfl, hdisj, hcell, rfl⟩
  exact loadVal_cell64 (sep_cast h2 (sep_assoc _ _ _))

private theorem apShortSlab_arena_reads_zero {m : Mem 64}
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

private theorem apV2Std3_shortSlab_wp :
    v2Std3ExtractedWpSpec 0 (nativeArenaDom (v2Std3Abi 0) 4096)
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  intro ro _ _ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro _ _ _ haMv haMvL _ hRoMem
    ins _ inBufs scrBufs _ hscr _ _ m hm hdisj
  obtain ⟨hSplit2, hnotPtr, hnotLen⟩ := apAdPost_split_ok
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
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) apAdPostPre3
        "lk_sf_v2_builtin_mv_len" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
    intro Q0 hQ0
    have hSp : apAdPostPre3 =
        (apAdPostPre1 ++ [lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: apAdPostMid := by
      dsimp only [apAdPostPre3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_len) hxPre hnotLen ?_
    exact ⟨mvLenPtr, haMvL, 2018#64, apLoadVal_ro_cell64 hRoCell hdisj, hQ0⟩
  have hMvPtrSpec : ∀ (Q0 : Post [i64]), Q0 (mvPtr, ()) m →
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) apAdPostPre3
        "lk_sf_v2_builtin_mv_ptr" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
    intro Q0 hQ0
    dsimp only [apAdPostPre3]
    refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_ptr) hxPre hnotPtr ?_
    exact ⟨mvPtr, haMv, hQ0⟩
  have hArenaSpec : ∀ (slabPtr filePtr fileLen : BitVec 64),
      let outPtr := (scrBufs.getD 1 (0#64, [])).1
      foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) (apAdPostPre3 ++ [lk_sf_v2_check_arena_native])
        "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64]
        (slabPtr, 0#64, filePtr, fileLen, mvPtr, outPtr, ()) m
        (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (v2Std3Abi 0).outs outs ∧
          rets.1 = 15#64 ∧ outs = #[encodeU64LE 0])
        (fun _ _ _ _ => False) := by
    intro slabPtr filePtr fileLen
    have hOut := apShortSlab_arena_reads_zero hscr hm
    have hSp : apAdPostPre3 ++ [lk_sf_v2_check_arena_native] =
        apAdPostPre3 ++ lk_sf_v2_check_arena_native :: [] := rfl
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
      (apAdPostPre3 ++ [lk_sf_v2_check_arena_native]) ++ lk_sf_v2_check_single_file_std3 :: [] := by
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
      (apAdPostPre3 ++ [lk_sf_v2_check_arena_native])
      "lk_sf_v2_builtin_mv_len" [] [i64] () m (fun r m' => r = (2018#64, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
    have hnot : "lk_sf_v2_builtin_mv_len" ∉ [lk_sf_v2_check_arena_native].map Fn.name := by decide
    rw [foldFnEnv_append _ _ hxPre, foldFnEnv_eq_of_not_mem hnot]
    exact hMvLenSpec _ ⟨rfl, rfl⟩
  have hMvPtr2 : foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro)
      (apAdPostPre3 ++ [lk_sf_v2_check_arena_native])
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

/-- **Zero-Hypothesis (`isForall = false`) Live `Amd64.Native.byteSemRoRel8M` Theorem Routed
Through `lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M`:**
proves `Spec`, genuine non-vacuity (`¬ Spec ... (fun _ _ => False)`), existential `Returns`, and
universal `Returns → Q` on real compiled `1,345`-fn `lkSfV2KissatX64Img`
(`lk_sf_v2_check_single_file_std3`, `v2Std3Abi 0`)! -/
theorem lkSfV2KissatX64_v2Std3_accelPlug_shortSlab_spec_and_returns :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ _ => False)) ∧
    (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (∀ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs →
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  have ⟨hspec, hret⟩ := lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M (slabLen := 0)
    (maxBytes := 4096) (Q := fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])
    (by decide) (fun ro hconf hAddrs _ _ _ => apV2Std3_shortSlab_wp ro hconf hAddrs)
  have hdom : nativeArenaDom (v2Std3Abi 0) 4096 #[[]] = true := by decide
  obtain ⟨obs0, hobs0, hrc0, houts0⟩ := RoCodeImage.total_of_spec hspec hdom
  have hNonVac : ¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ _ => False) := fun hF => RoCodeImage.post_of_returns hF hdom hobs0
  exact ⟨hspec, hNonVac, ⟨obs0, hobs0, hrc0, houts0⟩, fun obs hr => hret #[[]] obs hdom hr⟩

/-! ## 2. Real `8 MiB` x86-64 `lkSfV2TcX64SccCert.sem` Live Hit/Miss `0`-Hyp Witness -/

/-- **Zero-Hypothesis (`isForall = false`) Real `8 MiB` x86-64 `lkSfV2TcX64SccCert.sem` Live
Hit/Miss `lk_sf_v2_accel_cb` Witness (`XPost := False`, `0` leaks, ZERO `hNb5Safe`, ZERO
`hCbMiss`):**
instantiates MR 172's live hit/miss 32-fn `lk_sf_v2_accel_cb` directly onto real compiled `8 MiB`
x86-64 `lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`, `4_194_304 + 26 * 129 * 1024 <= 7_864_320`)
for ALL `7` MR 128 TC entries, ALL `4` V2 TC adapters, AND direct 32-fn `lk_sf_v2_accel_cb`
(whose internal `lk_tc_check`/`lk_tc_is_def_eq` also dispatch to `lkSfV2TcX64SccCert.sem`!)! -/
theorem lkSfV2X64_tcSccCert_v2Plug_live_zero_hyp :
    let pwHooks : BitVec 64 := 0x60000#64
    let pwTcSt : BitVec 64 := 0x60030#64
    let pwHkCfg : BitVec 64 := 0x60108#64
    let pwMvTrig : BitVec 64 := 0x60128#64
    let pwMctx : BitVec 64 := 0x60158#64
    let pwNbTrig : BitVec 64 := 0x601C0#64
    let pwNbCtx : BitVec 64 := 0x601F8#64
    let pwActx : BitVec 64 := 0x60260#64
    let pwTbl : BitVec 64 := 0x60270#64
    let pwSingH : BitVec 64 := 0x60298#64
    let pwPins : BitVec 64 := 0x602A0#64
    let pwCtxRaw : BitVec 64 := 0x602C0#64
    let pwOutErr : BitVec 64 := 0x602E8#64
    let pwWctx : BitVec 64 := 0x602F0#64
    let pwTc : BitVec 64 := 0x60350#64
    let pwAccelCb : BitVec 64 := 0x80000100#64
    let pwExecPtr : BitVec 64 := 0x800001B0#64
    let semX64 := lkSfV2TcX64SccCert.sem (sfMpzBoundLeCompiledEnv witPlugPsi)
    let ΓAdX64 := sfV2AdTcEnv witPlugRo witPlugPsi
      (fun G => lkSfV2TcX64SccCert.sem G) (sfMpzBoundLeCompiledEnv witPlugPsi)
    let ΓCbX64 := sfV2AccelCbEnv witPlugRo witPlugPsiBase lkSfV2X64PlugCbBaseΓ
    4096 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 3670016 ∧
    4194304 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 7864320 ∧
    ∃ (pSort pCi : BitVec 64) (H : LkHeapMap) (mLive mTc7 mCb : Mem 64),
      let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
      let plugExt :=
        SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64
        pwHooks pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl
        pwSingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp 0#32
      let cfg7 := sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwTc pwHooks
        0#32 lkEnvEmpty (rcUnit 1#64) (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
      let inv7 := SfTcMemSafeInvAtMemReachCleanEx cfg7 AllocMap.empty plugExt
      let preLive := SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwCtxRaw pwHooks
        16#64 128#64 0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty plugExt
      let R0 := rcUnit pSort
      pwHooks ≠ 0#64 ∧ pwAccelCb ≠ 0#64 ∧ pwExecPtr ≠ 0#64 ∧ pSort ≠ 0#64 ∧ pCi ≠ 0#64 ∧
      LiveExprIn H pSort (.sort .zero) ∧
      -- (1) ALL 7 MR 128 TC entries directly in real compiled 8 MiB `lkSfV2TcX64SccCert.sem`:
      semX64 "lk_tc_check" [i64, i64, i64] [i64] (pwTc, pSort, 1#64, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      semX64 "lk_tc_ensure_sort" [i64, i64, i64] [i64] (pwTc, pSort, 0#64, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      semX64 "lk_tc_is_prop" [i64, i64] [i32] (pwTc, pSort, ()) mTc7
        (fun (res, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' R0 AllocMap.empty emp 0 128 m' ∧
          (res ≠ 2#32 → ∃ k' < 128, inv7 H' R0 AllocMap.empty emp 0 k' m'))
        (fun _ _ _ _ => False) ∧
      semX64 "lk_tc_is_def_eq" [i64, i64, i64] [i32] (pwTc, pSort, pSort, ()) mTc7
        (fun (_, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      semX64 "lk_tc_whnf" [i64, i64] [i64] (pwTc, pSort, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      semX64 "lk_tc_infer" [i64, i64] [i64] (pwTc, pSort, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ k' < 128, inv7 H' (rcAdd1 R0 r) AllocMap.empty emp 0 k' m' ∧
            ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      semX64 "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (pwTc, pSort, 0#64, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      -- (2) ALL 4 V2 TC adapters directly over real compiled 8 MiB `lkSfV2TcX64SccCert.sem`:
      ΓAdX64 "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, 1#64, pwOutErr, ()) mLive
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) ∧
          (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) pwOutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAdX64 "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, 0#64, pwOutErr, ()) mLive
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) ∧
          (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) pwOutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAdX64 "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, pwOutErr, ()) mLive
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) pwOutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      ΓAdX64 "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, pSort, pwOutErr, ()) mLive
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) pwOutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      -- (3) Direct live hit/miss execution of REAL 32-fn `lk_sf_v2_accel_cb` over X64 TC cert:
      ΓCbX64 "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
        (sfuWitRt, pwWctx, pSort, pwActx, ()) mCb
        (fun (res, ()) m' => ∃ werr' H' R_ext' A_ext' mEnv' mExt',
          plugExt H' R_ext' A_ext' mExt' ∧
          lkEnvLiveMemVerCov H' (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty mEnv' ∧
          (werr' ≠ 0#32 → res = 0#64) ∧
          (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) ∧
          (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty (allocMapUnion AllocMap.empty
            (allocMapUnion A_ext' AllocMap.empty)) ⋆
            TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64
              128#64 werr' 0#32 1#32 1#32 sfuWitEnvP 0#64 ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨_, _, pSort, pCi, H, mLive, mTc7, mCb, hHk0, hCb0, hEx0, hS0, hCi0, hLiveS,
    hT1, hT2, hT3, hT4, hT5, hT6, hT7, hA1, hA2, hA3, hA4, hCb⟩ := sfV2AccelTcPlug_zero_hyp_witness
  have hL := lkSfV2X64_budgetWitSemL2_le_tcSccCert (sfMpzBoundLeCompiledEnv witPlugPsi)
  have hAd := lkSfV2X64_adTcEnv_budgetWit_le_tcSccCert witPlugRo witPlugPsi
    (sfMpzBoundLeCompiledEnv witPlugPsi)
  have hCbL := lkSfV2X64_accelCbEnv_witPlug_le_tcSccCert
  exact ⟨lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128),
    lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128),
    pSort, pCi, H, mLive, mTc7, mCb, hHk0, hCb0, hEx0, hS0, hCi0, hLiveS,
    hL _ _ _ _ _ _ _ hT1, hL _ _ _ _ _ _ _ hT2, hL _ _ _ _ _ _ _ hT3, hL _ _ _ _ _ _ _ hT4,
    hL _ _ _ _ _ _ _ hT5, hL _ _ _ _ _ _ _ hT6, hL _ _ _ _ _ _ _ hT7,
    hAd _ _ _ _ _ _ _ hA1, hAd _ _ _ _ _ _ _ hA2, hAd _ _ _ _ _ _ _ hA3, hAd _ _ _ _ _ _ _ hA4,
    hCbL _ _ _ _ _ _ _ hCb⟩

/-! ## 3. Compile-Time `MetaM`-Verified `0`-Hypothesis X64 Master Witness -/

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`) X64
Live AccelPlug + Dynamic 12-Pin Capstone Master Witness (`<= std3`, `0` Arm64 imports, `0` open
structures):**
jointly certifies ALL `7` pillars simultaneously on `Amd64.Native.byteSemRoRel8M`:
1. Real compiled `1,345`-fn `670 KB` x86-64 `lkSfV2KissatX64Img_built` + extracted `.data.rel.ro`
   `lk_sf_native_bin_table` & `.rodata` `mv_kissat` (`2,018 B`) at `baseAddr = 2^63`,
2. Real `lkSfV2X64_bvSolve_alignedSlabIndep` + `MR 105` `bvSolve_kissatUnsat_alignedSlabIndep_20`,
3. MR 172 live hit/miss 32-fn `lk_sf_v2_accel_cb` total memory safety (`XPost := False`, `0` leaks,
   ZERO `hNb5Safe`, ZERO `hCbMiss`) on REAL compiled `8 MiB` x86-64 `lkSfV2TcX64BudgetApi` &
   `lkSfV2TcX64SccCert.sem` (ALL `7` MR 128 TC entries + ALL `4` V2 TC adapters + 32-fn callback +
   `sfV2AccelTcPlug_zero_hyp_witness`),
4. Live `Amd64.Native.byteSemRoRel8M` `Spec` + genuine non-vacuity (`¬ Spec ... False`) +
   existential & universal `Returns` on `lkSfV2KissatX64Img` via
   `lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M`,
5. Real `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` + dynamic
   12-pin adapters + live `lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode` via
   `lkSfV2KissatX64_modeVWithJit_accelPlug_pinDyn_fnSpecGen_8M`,
6. Closed SysV x86-64 `JitWpX64` Tier-3 Mode-V coupling
   `lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64`,
7. Complete MR 170 / MR 163 dynamic 12-pin witness (`lkSfV2X64CanonΨ1b` & `lkSfV2AccelCodeSpec`
   null-miss, ALL `4/4` `lk_sf_v2_ad_*` in `lkSfV2X64CanonΓ`, and
   `UnivV2PinDynWitness.nv_univV2PinDyn_zero_hyp`)! -/
theorem lkSfV2AccelPlugX64_zero_hyp_witness :
    -- 1. Real 1,345-fn 670 KB x86-64 binary + extracted `.data.rel.ro` & `.rodata` at 2^63:
    (lkSfV2KissatX64Built lkSfV2KissatX64Img ∧
      let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
      let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
      LkSfV2CodeAddrsNonNull ro ∧ RoConformsAt lkSfV2KissatMod ro ∧
      ∃ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (Rro : Mem 64 → Prop),
        ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
        ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
        ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
        ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
        ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
        mv_kissat.length = 2018 ∧
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem) ∧
    -- 2. Unconditional `bvSolveVerifiedBin` slab-independence + Kissat UNSAT `= 20`:
    ((∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA
        kissatWorkCap8K rc) ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA
        kissatWorkCap8K 20) ∧
    -- 3. MR 172 live hit/miss 32-fn `lk_sf_v2_accel_cb` total memory safety on real `8 MiB` x86-64
    --    `lkSfV2TcX64SccCert.sem` (ALL 7 TC entries + ALL 4 V2 adapters + 32-fn callback, ZERO
    --    `hNb5Safe`, ZERO `hCbMiss`):
    (let pwHooks : BitVec 64 := 0x60000#64
     let pwTcSt : BitVec 64 := 0x60030#64
     let pwHkCfg : BitVec 64 := 0x60108#64
     let pwMvTrig : BitVec 64 := 0x60128#64
     let pwMctx : BitVec 64 := 0x60158#64
     let pwNbTrig : BitVec 64 := 0x601C0#64
     let pwNbCtx : BitVec 64 := 0x601F8#64
     let pwActx : BitVec 64 := 0x60260#64
     let pwTbl : BitVec 64 := 0x60270#64
     let pwSingH : BitVec 64 := 0x60298#64
     let pwPins : BitVec 64 := 0x602A0#64
     let pwCtxRaw : BitVec 64 := 0x602C0#64
     let pwOutErr : BitVec 64 := 0x602E8#64
     let pwWctx : BitVec 64 := 0x602F0#64
     let pwTc : BitVec 64 := 0x60350#64
     let pwAccelCb : BitVec 64 := 0x80000100#64
     let pwExecPtr : BitVec 64 := 0x800001B0#64
     let semX64 := lkSfV2TcX64SccCert.sem (sfMpzBoundLeCompiledEnv witPlugPsi)
     let ΓAdX64 := sfV2AdTcEnv witPlugRo witPlugPsi
       (fun G => lkSfV2TcX64SccCert.sem G) (sfMpzBoundLeCompiledEnv witPlugPsi)
     let ΓCbX64 := sfV2AccelCbEnv witPlugRo witPlugPsiBase lkSfV2X64PlugCbBaseΓ
     4096 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 3670016 ∧
     4194304 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 7864320 ∧
     4096 + tcMemSafeDagConst 0 * 129 * 1024 ≤ sfBudgetWitM0PlainMaxB ∧
     ∃ (pSort pCi : BitVec 64) (H : LkHeapMap) (mLive mTc7 mCb : Mem 64),
       let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
       let plugExt :=
         SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64
         pwHooks pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl
         pwSingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
         [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp 0#32
       let cfg7 := sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwTc pwHooks
         0#32 lkEnvEmpty (rcUnit 1#64) (by decide) (by decide) (by decide) (Or.inl rfl)
         (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
       let inv7 := SfTcMemSafeInvAtMemReachCleanEx cfg7 AllocMap.empty plugExt
       let preLive := SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwCtxRaw pwHooks
         16#64 128#64 0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty plugExt
       let R0 := rcUnit pSort
       LiveExprIn H pSort (.sort .zero) ∧
       semX64 "lk_tc_check" [i64, i64, i64] [i64] (pwTc, pSort, 1#64, ()) mTc7
         (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
           inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
           (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       semX64 "lk_tc_ensure_sort" [i64, i64, i64] [i64] (pwTc, pSort, 0#64, ()) mTc7
         (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
           inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
           (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
       semX64 "lk_tc_is_prop" [i64, i64] [i32] (pwTc, pSort, ()) mTc7
         (fun (res, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
           inv7 H' R0 AllocMap.empty emp 0 128 m' ∧
           (res ≠ 2#32 → ∃ k' < 128, inv7 H' R0 AllocMap.empty emp 0 k' m'))
         (fun _ _ _ _ => False) ∧
       semX64 "lk_tc_is_def_eq" [i64, i64, i64] [i32] (pwTc, pSort, pSort, ()) mTc7
         (fun (_, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
           inv7 H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
       semX64 "lk_tc_whnf" [i64, i64] [i64] (pwTc, pSort, ()) mTc7
         (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
           inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
           (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       semX64 "lk_tc_infer" [i64, i64] [i64] (pwTc, pSort, ()) mTc7
         (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
           inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
           (r ≠ 0#64 → ∃ k' < 128, inv7 H' (rcAdd1 R0 r) AllocMap.empty emp 0 k' m' ∧
             ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       semX64 "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (pwTc, pSort, 0#64, ()) mTc7
         (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
           inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
           (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
       ΓAdX64 "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
         (pwCtxRaw, sfuWitEnvP, 0#32, pSort, 1#64, pwOutErr, ()) mLive
         (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
           (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) ∧
           (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
             cell (t := i32) pwOutErr errOut) m') (fun _ _ _ _ => False) ∧
       ΓAdX64 "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
         (pwCtxRaw, sfuWitEnvP, 0#32, pSort, 0#64, pwOutErr, ()) mLive
         (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
           (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) ∧
           (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
             cell (t := i32) pwOutErr errOut) m') (fun _ _ _ _ => False) ∧
       ΓAdX64 "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
         (pwCtxRaw, sfuWitEnvP, 0#32, pSort, pwOutErr, ()) mLive
         (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧
           ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
           (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) pwOutErr errOut) m')
         (fun _ _ _ _ => False) ∧
       ΓAdX64 "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
         (pwCtxRaw, sfuWitEnvP, 0#32, pSort, pSort, pwOutErr, ()) mLive
         (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧
           ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
           (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) pwOutErr errOut) m')
         (fun _ _ _ _ => False) ∧
       ΓCbX64 "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
         (sfuWitRt, pwWctx, pSort, pwActx, ()) mCb
         (fun (res, ()) m' => ∃ werr' H' R_ext' A_ext' mEnv' mExt',
           plugExt H' R_ext' A_ext' mExt' ∧
           lkEnvLiveMemVerCov H' (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty mEnv' ∧
           (werr' ≠ 0#32 → res = 0#64) ∧
           (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) ∧
           (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty (allocMapUnion AllocMap.empty
             (allocMapUnion A_ext' AllocMap.empty)) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64
               128#64 werr' 0#32 1#32 1#32 sfuWitEnvP 0#64 ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ emp) m')
         (fun _ _ _ _ => False)) ∧
    -- 4. Live `Amd64.Native.byteSemRoRel8M` `Spec` + non-vacuity + `Returns` on X64 image:
    (lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
        (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
        (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
      (¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
        (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
        (fun _ _ => False)) ∧
      (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
        obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
      (∀ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs →
        obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])) ∧
    -- 5. Real `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit`:
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
       lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     x64Target.FnSpecGen h (some ro)
       (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
       (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
         [i64, i64, i64, i64, i64, i64] [i32])
       (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0) ∧
    -- 6. Closed SysV x86-64 `JitWpX64` Tier-3 Mode-V coupling:
    V2ModeVJitExecSound (lkSfV2X64_jitWpX64RealizedExecRel jitWpX64EmitX64Real) ∧
    -- 7. Complete MR 170 / MR 163 dynamic 12-pin witness on `lkSfV2X64CanonΓ`:
    (lkSfV2X64CanonΨ1b sfBotCodeSpec apWitRo 0x80000240#64 [i64, i64, i64, i64] [i64]
        (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅)
        (fun _ _ _ _ => False) ∧
      lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain apWitRo 0x80000240#64 [i64, i64, i64, i64] [i64]
        (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅)
        (fun _ _ _ _ => False) ∧
      (let Ψlive := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain apWitRo
       let K := kBudget 0 128 6 0 + 1
       let Γr : Env := fun g a b xs m Q _ =>
         lkTcFullRecBelow (sfTcCompiledExtEnv Ψlive) K g a b xs m Q (fun _ _ _ _ => False)
       sfV2Ad4SpecsAt (lkSfV2X64CanonΓ apWitRo)
         (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
           (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) apWitRo)
         0x80000100#64 0x80000140#64 0x80000180#64 0x800001c0#64
         (Γr "lk_tc_check" [i64, i64, i64] [i64])
         (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
         (Γr "lk_tc_is_prop" [i64, i64] [i32])
         (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32])) ∧
      (¬ lkSfEnvPassesPins ({} : LkEnv) (kwPinSpecs kissatWorkCap8K 20)) ∧
      (¬ lkSfEnvPassesPins ({} : LkEnv) (kwPinSpecs kissatWorkCap 0)) ∧
      (mv_kissat_cic.length = 2018 ∧ decodeU64LE mv_kissat_cic = 2018 ∧
        decodeLkmvBlob mv_kissat_cic = some (kwPinBlob kissatWorkCap8K 20)) ∧
      (mv_kissat_cic_64k.length = 2018 ∧ decodeU64LE mv_kissat_cic_64k = 2018 ∧
        decodeLkmvBlob mv_kissat_cic_64k = some (kwPinBlob kissatWorkCap 20)) ∧
      (mv_kissat.length = 2018 ∧ decodeU64LE mv_kissat = 2018 ∧
        decodeLkmvBlob mv_kissat = some (kwPinBlob kissatWorkCap 20)) ∧
      lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
      V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
      (∃ budSub8 bud8,
        WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissat9ModeV ocKissat10 ∧
        ¬ IsDefEqCastB (fun k => k ≤ 8) bud8 envKissat9ModeV ocKissat10 0 (fun _ => 0) []
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat,
             trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []])
          (trNatLit 20) (.const vNameNat []))) := by
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  have hRo := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    (Int64.ofNat (2 ^ 63)) (by decide) hFit
  have hRoExtract := rodataMemAt_extract_v2NativeBinTable_and_builtinMv hRo.2.1
  have hSlab := lkSfV2X64_bvSolve_alignedSlabIndep kissatUnsatBA kissatFuelBA kissatWorkCap8K
    bvSolve_kissatUnsat_8K_qbe3WpSingleton
  have hShort := lkSfV2KissatX64_v2Std3_accelPlug_shortSlab_spec_and_returns
  have hFnSpec := lkSfV2KissatX64_modeVWithJit_accelPlug_pinDyn_fnSpecGen_8M
    (Int64.ofNat (2 ^ 63)) (by decide) hFit
  obtain ⟨hBp, hBm, pSort, pCi, H, mLive, mTc7, mCb, _, _, _, _, _, hLiveS,
    hT1, hT2, hT3, hT4, hT5, hT6, hT7, hA1, hA2, hA3, hA4, hCb⟩ :=
    lkSfV2X64_tcSccCert_v2Plug_live_zero_hyp
  obtain ⟨hEmp8, hEmp0, _, _, _, _, hDecCic, hDecCic64, hDecMv, ⟨hPass8, _, hSlab20, _⟩,
    ⟨hPf147, hEval20⟩, ⟨_, _, hObs0⟩⟩ := nv_univV2PinDyn_zero_hyp
  refine ⟨⟨lkSfV2KissatX64Img_built, hRo.1, hRo.2.1, hRoExtract⟩,
    ⟨hSlab, hSlab20⟩,
    ⟨hBp, hBm, sfV2AccelTcPlug_zero_hyp_witness.1,
     pSort, pCi, H, mLive, mTc7, mCb, hLiveS,
     hT1, hT2, hT3, hT4, hT5, hT6, hT7, hA1, hA2, hA3, hA4, hCb⟩,
    hShort,
    hFnSpec.1,
    hFnSpec.2.2.2.2,
    ⟨lkSfV2X64CanonΨ1b_nonvacuous_null sfBotCodeSpec apWitRo rfl,
     lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null apWitRo rfl,
     lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 apWitRo
       (lkSfV2X64_kissatAccelCodeSpec_mono apWitRo) (fun _ _ _ _ _ _ _ h => h) apWitRo_adOpsMatch,
     hEmp8, hEmp0, hDecCic, hDecCic64, hDecMv, hPass8, hPf147, hEval20, hObs0⟩⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard on ALL 3
-- headline witnesses.
#eval show Lean.MetaM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``lkSfV2KissatX64_v2Std3_accelPlug_shortSlab_spec_and_returns
            , ``lkSfV2X64_tcSccCert_v2Plug_live_zero_hyp
            , ``lkSfV2AccelPlugX64_zero_hyp_witness ] do
    let some ci := env.find? nm | throwError "missing headline theorem {nm}"
    if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
      throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2AccelPlugX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#assert_std3 lkSfV2KissatX64_v2Std3_accelPlug_shortSlab_spec_and_returns
#assert_std3 lkSfV2X64_tcSccCert_v2Plug_live_zero_hyp
#assert_std3 lkSfV2AccelPlugX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2AccelPlugX64Test
