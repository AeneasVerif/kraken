/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.FrontDoorFlat
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor

/-!
# CEC Front-Door Segment Certificate (`Cec.Build.Arm64.FrontDoor`)

Certifies all `20` C0 functions of `cecFrontDoorPairModule` against `Oracle.Arm64.FrontDoor.ext`
(sole extern `cec_check_bytes`, bound `1824` B) on AAPCS64 Arm64 (`maxBound = 4096`, `0`
`Spill`/`Live` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Cec.Build
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Cec.Build.cecFdFlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor.hints)
  (ext := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 4096) (pruneExt := true)

theorem cecFd_fns_eq : cecFrontDoorPairModule.fns = SegChunks.allFns [cert] := by
  change cecFrontDoorPairModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact cecFdFlatMod_fns_eq.symm

theorem cecFd_link :
    checkLinkList armLayout Oracle.Arm64.FrontDoor.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `cecFrontDoorPairModule` (`20` fns, `1` extern, `maxBound = 4096`). -/
@[expose] noncomputable def cecFdLC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      cecFrontDoorPairModule Oracle.Arm64.FrontDoor.ext [] 0 4096 :=
  LinkedCert.ofSegs [cert] cecFd_fns_eq cecFd_link

end LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor
