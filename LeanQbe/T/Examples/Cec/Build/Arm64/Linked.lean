/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Build.Arm64.Core
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Kissat + Bitblast Core + CEC Core` (AAPCS64 Arm64)

Assembles `cecCert := KLinked.kbCoreCert.append Core.cecCoreLC rfl (by t_kernel_rfl)` with zero
Kissat or Bitblast Core recompilation and links it directly to computable `EmitData.{fns, hints}`
(`cec_emit_eq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.Linked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.KissatLink

/-- Closed plan-inlined linked module `KLinked.kbCoreMod.fns ++ cecCoreFns` (`519` fns). -/
@[expose] def cecMod : Module :=
  cecPlanLinkedMod

theorem h_cec_fns :
    cecMod.fns = KLinked.kbCoreMod.fns ++ cecCoreModule.fns :=
  rfl

theorem h_cec_link :
    checkLinkList armLayout [] (KLinked.kbCoreCert.chunks ++ Core.cecCoreLC.chunks) = true := by
  t_kernel_rfl

/-- Zero-recomp linked cert `KLinked.kbCoreCert.append Core.cecCoreLC` (`maxBound = 4096`). -/
@[expose] noncomputable def cecCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean cecMod [] [] 0 4096 :=
  KLinked.kbCoreCert.append Core.cecCoreLC h_cec_fns h_cec_link

theorem cec_fns_eq : EmitData.fns = chunksFns cecCert.chunks := by
  change cecMod.fns = chunksFns cecCert.chunks
  exact cecCert.fns_eq

/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_bytes"` in `cecCert`. -/
theorem cec_bound_le : cecCert.bound "cec_check_bytes" ≤ 4096 :=
  cecCert.bound_le_max "cec_check_bytes"

/-- Exact stack bound (`1776` B, `≤ 2048` B) for `"cec_check_bytes"` in `cecCert`. -/
theorem cec_bound_eq : cecCert.bound "cec_check_bytes" = 1776 := by
  t_kernel_rfl

/-- Tight stack bound (`≤ 2048` B) for `"cec_check_bytes"` in `cecCert`. -/
theorem cec_bound_le_2048 : cecCert.bound "cec_check_bytes" ≤ 2048 := by
  rw [cec_bound_eq]; decide

/-- Whole-module stack bound check (`≤ 4096` B across all `519` functions). -/
theorem cec_bounds_le : cecCert.bounds.all (fun p => Nat.ble p.2 4096) = true := by
  t_kernel_rfl

private theorem h_cec_core_hints :
    LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.hints =
      chunksHints Core.cecCoreLC.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

theorem cec_hints_eq : EmitData.hints = chunksHints cecCert.chunks := by
  change (KEmitData.kissatHints ++
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints) ++
      LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.hints =
    chunksHints ((LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++
      Bitblast.Build.Arm64.Core.coreLC.chunks) ++ Core.cecCoreLC.chunks)
  rw [chunksHints_append, chunksHints_append,
    KLinked.h_kissat_hints, KHints.S15.core_hints_eq, h_cec_core_hints]
  rfl

/-- Kernel-proven bridge connecting computable `EmitData.{fns, hints}` directly to `cecCert`. -/
theorem cec_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        EmitData.fns EmitData.hints =
      Except.ok (cecCert.code, cecCert.bounds) := by
  rw [cec_fns_eq, cec_hints_eq]
  exact cecCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Cec.Build.Arm64.Linked
