/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
public import LeanQbe.T.Examples.Kissat.Build.Amd64.FEmitData
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
import LeanQbe.T.Amd64.KissatFidelityObjS0
import LeanQbe.T.Amd64.KissatFidelityObjS1
import LeanQbe.T.Amd64.KissatFidelityObjS2
import LeanQbe.T.Amd64.KissatFidelityObjS3
import LeanQbe.T.Amd64.KissatFidelityObjS4
import LeanQbe.T.Amd64.KissatFidelityObjS5
import LeanQbe.T.Amd64.KissatFidelityObjS6
import LeanQbe.T.Amd64.KissatFidelityObjS7
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Certified `.o` Byte Provenance for Kissat `fullCert` on SysV x86-64 (`KissatFidelityObj`)

1. `fid_x64_emit_eq`: kernel `compileModule` equality linking computable
   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to
   `(Full.fullCert.code, Full.fullCert.bounds)` (`418` fns, `0` `Proofs.*` imports).
2. `fid_x64_obj_sound`: closed-module (`loopAlign = false`, `relocs = []`) instantiation of
   `AsmV2.lowerDirectives_closed_sound` on `Full.fullCert.code`: the emitted `.text` bytes are
   exactly `assembleX64With rc fullCert.code` and refine the directive program
   (`CodeBlobRefinesProg XedKrakenDecodeRel`).
3. `fid_x64_obj_sound_aligned`: closed-module (`loopAlign = true`, `relocs = []`) instantiation of
   `AsmV2.lowerDirectives_closed_sound_aligned` on `Full.fullCert.code`: exposes `DirsNopPadded`
   and full `CodeBlobRefinesProg XedKrakenDecodeRel` refinement for the loop-aligned `.text` bytes.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObj

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

/-- `FEmitData.hints` is exactly the hint list of `Full.fullCert.chunks`. -/
theorem fid_x64_hints_eq : FEmitData.hints = chunksHints Full.fullCert.chunks := by
  change FEmitData.hints = chunksHints (SegChunks.allChunks Full.allSegChunks)
  unfold FEmitData.hints
  refine hints_of_take_eq x64Target 281 ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 278 3 KissatFidelityObjS7.h_sub_Search ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 266 12 KissatFidelityObjS7.h_sub_Walk ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 264 2 KissatFidelityObjS7.h_sub_Probe ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 261 3 KissatFidelityObjS7.h_sub_Reorder ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 251 10 KissatFidelityObjS7.h_sub_Factor ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 239 12 KissatFidelityObjS7.h_sub_Eliminate ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 228 11 KissatFidelityObjS6.h_sub_Definition ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 220 8 KissatFidelityObjS5.h_sub_Gates ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 214 6 KissatFidelityObjS5.h_sub_Forward ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 198 16 KissatFidelityObjS4.h_sub_Sweep ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 184 14 KissatFidelityObjS4.h_sub_Kitten ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 147 37 KissatFidelityObjS3.h_sub_Congruence ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 142 5 KissatFidelityObjS2.h_sub_Dense ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 136 6 KissatFidelityObjS2.h_sub_Substitute ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 132 4 KissatFidelityObjS2.h_sub_Transitive ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 128 4 KissatFidelityObjS2.h_sub_Backbone ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 110 18 KissatFidelityObjS2.h_sub_Vivify ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 106 4 KissatFidelityObjS1.h_sub_Lucky ?_ ?_; t_kernel_rfl
  refine hints_take_split1 x64Target 105 KissatFidelityObjS1.h_sub_Extend ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 103 2 KissatFidelityObjS1.h_sub_Restart ?_ ?_; t_kernel_rfl
  refine hints_take_split1 x64Target 102 KissatFidelityObjS1.h_sub_Decide ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 98 4 KissatFidelityObjS1.h_sub_Analyze ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 96 2 KissatFidelityObjS1.h_sub_Learn ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 91 5 KissatFidelityObjS1.h_sub_Minimize ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 85 6 KissatFidelityObjS1.h_sub_Deduce ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 81 4 KissatFidelityObjS1.h_sub_Reduce ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 73 8 KissatFidelityObjS1.h_sub_Compact ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 55 18 KissatFidelityObjS1.h_sub_Collect ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 52 3 KissatFidelityObjS0.h_sub_Parse ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 46 6 KissatFidelityObjS0.h_sub_PropSearch ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 41 5 KissatFidelityObjS0.h_sub_Internal ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 38 3 KissatFidelityObjS0.h_sub_Bump ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 35 3 KissatFidelityObjS0.h_sub_Tiers ?_ ?_; t_kernel_rfl
  refine hints_take_split1 x64Target 34 KissatFidelityObjS0.h_sub_Clause ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 31 3 KissatFidelityObjS0.h_sub_Backtrack ?_ ?_; t_kernel_rfl
  refine hints_take_split1 x64Target 30 KissatFidelityObjS0.h_sub_Heap ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 15 15 KissatFidelityObjS0.h_sub_Watch ?_ ?_; t_kernel_rfl
  refine hints_take_split1 x64Target 14 KissatFidelityObjS0.h_sub_Arena ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 8 6 KissatFidelityObjS0.h_sub_Limits ?_ ?_; t_kernel_rfl
  refine hints_take_split x64Target 5 3 KissatFidelityObjS0.h_sub_Dimacs ?_ ?_; t_kernel_rfl
  refine hints_take_init x64Target 5 KissatFidelityObjS0.h_sub_Float64 ?_; t_kernel_rfl

/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/
theorem fid_x64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=
  Full.fullCert.fns_eq

/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/
theorem fid_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints =
      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by
  rw [fid_x64_fns_eq, fid_x64_hints_eq]
  exact Full.fullCert.compiled.compileModule_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`. -/
theorem fid_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc Full.fullCert.code none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc Full.fullCert.code baseAddr
      let exe := layout.apply Full.fullCert.code
      (∃ hsmall : exe.sizeBefore Full.fullCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host Full.fullCert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        Full.fullCert.code layout blob :=
  lowerDirectives_closed_sound globals Full.fullCert.code true lm h hno baseAddr

/-- Closed-module (`loopAlign = true`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`: exposes `DirsNopPadded` and `CodeBlobRefinesProg XedKrakenDecodeRel`. -/
theorem fid_x64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code true true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Kraken.X64.Directive),
      DirsNopPadded Full.fullCert.code dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := layout.apply dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob :=
  lowerDirectives_closed_sound_aligned globals Full.fullCert.code true lm h hno baseAddr

end LeanQbe.T.Amd64.KissatFidelityObj
