/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.Build.Arm64.Linked
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Zero-Recomp Modular Linked Certificate for Front-Door + CEC + Bitblast + Kissat (Arm64)

Assembles `cecFdCert` over `FrontDoor.Link.cecFrontDoorLinkedMod` (`543` fns = `523`
`Linked.cecCert` + `20` `FrontDoor.cecFdLC`) via `LinkedCert.append` with zero recompilation, and
links it directly to computable `FrontDoorEmitData.{fns, hints}` (`cecFd_emit_eq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Link

/-- Closed `543`-fn plan-inlined Front-Door + CEC + Bitblast + Kissat module. -/
@[expose] def cecFdMod : Module :=
  cecFrontDoorLinkedMod

theorem h_cecFd_fns :
    cecFdMod.fns = Linked.cecMod.fns ++ cecFrontDoorPairModule.fns :=
  rfl

theorem h_cecFd_link :
    checkLinkList armLayout [] (Linked.cecCert.chunks ++ FrontDoor.cecFdLC.chunks) = true := by
  t_kernel_rfl

/-- Closed zero-recomp AAPCS64 Arm64 `LinkedCert` (`543` fns, `0` externs, `0` exits,
`maxBound = 4096`). -/
@[expose] noncomputable def cecFdCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean cecFdMod [] [] 0 4096 :=
  Linked.cecCert.append FrontDoor.cecFdLC h_cecFd_fns h_cecFd_link

theorem cecFd_fns_eq : FrontDoorEmitData.fns = chunksFns cecFdCert.chunks := by
  change EmitData.fns ++ cecFrontDoorPairModule.fns =
    chunksFns (Linked.cecCert.chunks ++ FrontDoor.cecFdLC.chunks)
  rw [chunksFns_append, Linked.cec_fns_eq, FrontDoor.cecFdLC.fns_eq]

/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_bound_le : cecFdCert.bound "cec_check_aiger_pair" ≤ 4096 :=
  cecFdCert.bound_le_max "cec_check_aiger_pair"

/-- Exact stack bound (`1872` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_bound_eq : cecFdCert.bound "cec_check_aiger_pair" = 1872 := by
  t_kernel_rfl

/-- Tight Arm64 stack bound (`1872 ≤ 2048` B). -/
theorem cecFd_bound_le_2048 : cecFdCert.bound "cec_check_aiger_pair" ≤ 2048 := by
  rw [cecFd_bound_eq]; decide

/-- Whole-module stack bound check (`≤ 4096` B across all `543` functions). -/
theorem cecFd_bounds_le : cecFdCert.bounds.all (fun p => Nat.ble p.2 4096) = true := by
  t_kernel_rfl

private theorem h_cec_fd_hints :
    LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor.hints =
      chunksHints FrontDoor.cecFdLC.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor

theorem cecFd_hints_eq : FrontDoorEmitData.hints = chunksHints cecFdCert.chunks := by
  change EmitData.hints ++ LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor.hints =
    chunksHints (Linked.cecCert.chunks ++ FrontDoor.cecFdLC.chunks)
  rw [chunksHints_append, Linked.cec_hints_eq, h_cec_fd_hints]

/-- Kernel-proven bridge tying computable `FrontDoorEmitData.{fns, hints}` directly to
`cecFdCert`. -/
theorem cecFd_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FrontDoorEmitData.fns FrontDoorEmitData.hints =
      Except.ok (cecFdCert.code, cecFdCert.bounds) := by
  rw [cecFd_fns_eq, cecFd_hints_eq]
  exact cecFdCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
