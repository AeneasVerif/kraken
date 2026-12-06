/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Arm64.KissatFidelityObj
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Kissat + Bitblast` (AAPCS64 Arm64)

Assembles `kbCert := (Full.fullCert.append Core.coreLC).append KEntry.kEntryLC` with zero Kissat
recompilation and links it directly to computable `KEmitData.{fns, hints}` (`kb_emit_eq`), closing
`emit_asm` Gap #1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers

/-- Intermediate linked module `(kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns`. -/
@[expose] def kbCoreMod : Module :=
  { fns := (kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns,
    externs := [], exits := [] }

/-- Combined Kissat + Bitblast linked module (`bitblastPlanLinkedModOfPkg`). -/
@[expose] def kbMod : Module :=
  bitblastPlanLinkedModOfPkg kissatUnsatPkg fullPlan

theorem h_kbCore_fns :
    kbCoreMod.fns =
      LeanQbe.T.Examples.Kissat.Build.Arm64.Full.inlMod.fns ++ bbCoreModule.fns :=
  rfl

theorem h_kbCore_link :
    checkLinkList armLayout []
      (LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++
        Core.coreLC.chunks) = true := by
  t_kernel_rfl

/-- Intermediate cert linking `Kissat.Build.Arm64.Full` and `Bitblast.Build.Arm64.Core`. -/
@[expose] noncomputable def kbCoreCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean kbCoreMod [] [] 0 2048 :=
  LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.append Core.coreLC
    h_kbCore_fns h_kbCore_link

theorem h_kb_fns :
    kbMod.fns = kbCoreMod.fns ++ bbKEntryModule.fns := by
  change (kissatModule.inlinePlan fullPlan).fns ++ (bbCoreFns ++ [bvSolveBytesFn]) =
    ((kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns) ++ [bvSolveBytesFn]
  exact (List.append_assoc _ _ _).symm

theorem h_kb_link :
    checkLinkList armLayout [] (kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) = true := by
  t_kernel_rfl

/-- Modular linked cert `(Full.fullCert.append coreLC).append kEntryLC` (`maxBound = 2048`). -/
@[expose] noncomputable def kbCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean kbMod [] [] 0 2048 :=
  kbCoreCert.append KEntry.kEntryLC h_kb_fns h_kb_link

theorem kb_fns_eq : KEmitData.fns = chunksFns kbCert.chunks := by
  have h0 : KEmitData.fns = kbMod.fns := by
    change ((kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns) ++ [bvSolveBytesFn] =
      (kissatModule.inlinePlan fullPlan).fns ++ (bbCoreFns ++ [bvSolveBytesFn])
    exact List.append_assoc _ _ _
  rw [h0]
  exact kbCert.fns_eq

theorem kb_bound_le : kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  kbCert.bound_le_max "bv_solve_bytes"

theorem h_kissat_hints :
    KEmitData.kissatHints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks :=
  LeanQbe.T.Arm64.KissatFidelityObj.fid_arm64_hints_eq

theorem kb_hints_eq : KEmitData.hints = chunksHints kbCert.chunks := by
  have h1 :
      KEmitData.hints =
        KEmitData.kissatHints ++
          (LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
           LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints) := by
    change (KEmitData.kissatHints ++
        LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints) ++
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints = _
    exact List.append_assoc _ _ _
  have h2 : kbCert.chunks = kbCoreCert.chunks ++ KEntry.kEntryLC.chunks := rfl
  have h3 :
      kbCoreCert.chunks =
        LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++ Core.coreLC.chunks := rfl
  rw [h1, h2, h3, chunksHints_append, chunksHints_append, List.append_assoc, h_kissat_hints]
  have htail :
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
          LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints =
        chunksHints Core.coreLC.chunks ++ chunksHints KEntry.kEntryLC.chunks := by
    rw [KHints.S15.core_hints_eq, KHints.S15.kEntry_hints_eq]
    rfl
  rw [htail]

/-- Kernel-proven bridge connecting `KEmitData.{fns, hints}` directly to `kbCert`. -/
theorem kb_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        KEmitData.fns KEmitData.hints =
      Except.ok (kbCert.code, kbCert.bounds) := by
  rw [kb_fns_eq, kb_hints_eq]
  exact kbCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
