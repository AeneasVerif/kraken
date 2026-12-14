/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Examples.Kissat.Build.Arm64.FEmitData
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
import LeanQbe.T.Arm64.KissatFidelityObjS0
import LeanQbe.T.Arm64.KissatFidelityObjS1
import LeanQbe.T.Arm64.KissatFidelityObjS2
import LeanQbe.T.Arm64.KissatFidelityObjS3
import LeanQbe.T.Arm64.KissatFidelityObjS4
import LeanQbe.T.Arm64.KissatFidelityObjS5
import LeanQbe.T.Arm64.KissatFidelityObjS6
import LeanQbe.T.Arm64.KissatFidelityObjS7
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Certified `.o` Byte Provenance for Kissat `fullCert` on AAPCS64 Arm64 (`KissatFidelityObj`)

1. `fid_arm64_emit_eq`: kernel `compileModule` equality linking computable
   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to
   `(Full.fullCert.code, Full.fullCert.bounds)` (`418` fns, `0` `Proofs.*` imports).
2. `fid_arm64_obj_sound` & `fid_arm64_obj_sound_aligned`: closed-module (`loopAlign = false` /
   `true`, `relocs = []`) instantiations of `AsmV2.lowerDirectives_closed_sound` on
   `Full.fullCert.code`: the emitted `.text` blob is exactly `assembleArm64 fullCert.code choices`
   and every directive's bytes are sound (`DirsBytesSound`, grounded in `ArmXmlSpec` +
   `ArmMatchesKraken`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObj

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

/-- `FEmitData.hints` is exactly the hint list of `Full.fullCert.chunks`. -/
theorem fid_arm64_hints_eq : FEmitData.hints = chunksHints Full.fullCert.chunks := by
  change FEmitData.hints = chunksHints (SegChunks.allChunks Full.allSegChunks)
  unfold FEmitData.hints
  refine hints_of_take_eq armTarget 281 ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 278 3 KissatFidelityObjS7.h_sub_Search ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 266 12 KissatFidelityObjS7.h_sub_Walk ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 264 2 KissatFidelityObjS7.h_sub_Probe ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 261 3 KissatFidelityObjS7.h_sub_Reorder ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 251 10 KissatFidelityObjS7.h_sub_Factor ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 239 12 KissatFidelityObjS7.h_sub_Eliminate ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 228 11 KissatFidelityObjS6.h_sub_Definition ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 220 8 KissatFidelityObjS5.h_sub_Gates ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 214 6 KissatFidelityObjS5.h_sub_Forward ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 198 16 KissatFidelityObjS4.h_sub_Sweep ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 184 14 KissatFidelityObjS4.h_sub_Kitten ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 147 37 KissatFidelityObjS3.h_sub_Congruence ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 142 5 KissatFidelityObjS2.h_sub_Dense ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 136 6 KissatFidelityObjS2.h_sub_Substitute ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 132 4 KissatFidelityObjS2.h_sub_Transitive ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 128 4 KissatFidelityObjS2.h_sub_Backbone ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 110 18 KissatFidelityObjS2.h_sub_Vivify ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 106 4 KissatFidelityObjS1.h_sub_Lucky ?_ ?_; t_kernel_rfl
  refine hints_take_split1 armTarget 105 KissatFidelityObjS1.h_sub_Extend ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 103 2 KissatFidelityObjS1.h_sub_Restart ?_ ?_; t_kernel_rfl
  refine hints_take_split1 armTarget 102 KissatFidelityObjS1.h_sub_Decide ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 98 4 KissatFidelityObjS1.h_sub_Analyze ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 96 2 KissatFidelityObjS1.h_sub_Learn ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 91 5 KissatFidelityObjS1.h_sub_Minimize ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 85 6 KissatFidelityObjS1.h_sub_Deduce ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 81 4 KissatFidelityObjS1.h_sub_Reduce ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 73 8 KissatFidelityObjS1.h_sub_Compact ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 55 18 KissatFidelityObjS1.h_sub_Collect ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 52 3 KissatFidelityObjS0.h_sub_Parse ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 46 6 KissatFidelityObjS0.h_sub_PropSearch ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 41 5 KissatFidelityObjS0.h_sub_Internal ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 38 3 KissatFidelityObjS0.h_sub_Bump ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 35 3 KissatFidelityObjS0.h_sub_Tiers ?_ ?_; t_kernel_rfl
  refine hints_take_split1 armTarget 34 KissatFidelityObjS0.h_sub_Clause ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 31 3 KissatFidelityObjS0.h_sub_Backtrack ?_ ?_; t_kernel_rfl
  refine hints_take_split1 armTarget 30 KissatFidelityObjS0.h_sub_Heap ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 15 15 KissatFidelityObjS0.h_sub_Watch ?_ ?_; t_kernel_rfl
  refine hints_take_split1 armTarget 14 KissatFidelityObjS0.h_sub_Arena ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 8 6 KissatFidelityObjS0.h_sub_Limits ?_ ?_; t_kernel_rfl
  refine hints_take_split armTarget 5 3 KissatFidelityObjS0.h_sub_Dimacs ?_ ?_; t_kernel_rfl
  refine hints_take_init armTarget 5 KissatFidelityObjS0.h_sub_Float64 ?_; t_kernel_rfl

/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/
theorem fid_arm64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=
  Full.fullCert.fns_eq

/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/
theorem fid_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints =
      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by
  rw [fid_arm64_fns_eq, fid_arm64_hints_eq]
  exact Full.fullCert.compiled.compileModule_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`. -/
theorem fid_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 Full.fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) Full.fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  lowerDirectives_closed_sound globals Full.fullCert.code false true lm h hno

/-- Closed-module (`loopAlign = true`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`. -/
theorem fid_arm64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code true true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 Full.fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) Full.fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  lowerDirectives_closed_sound globals Full.fullCert.code true true lm h hno

end LeanQbe.T.Arm64.KissatFidelityObj
