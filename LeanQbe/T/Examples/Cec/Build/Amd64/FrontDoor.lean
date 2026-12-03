/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.FrontDoorFlat
public import LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor

/-!
# CEC Front-Door Segment Certificate (`Cec.Build.Amd64.FrontDoor`)

Certifies all `20` C0 functions of `cecFrontDoorPairModule` against `Oracle.Amd64.FrontDoor.ext`
(sole extern `cec_check_bytes`, bound `2056` B) on SysV x86-64 (`maxBound = 4096`, `0`
`Spill`/`Live` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Cec.Build
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Cec.Build.cecFdFlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor.hints)
  (ext := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 4096) (pruneExt := true)

theorem cecFd_fns_eq : cecFrontDoorPairModule.fns = SegChunks.allFns [cert] := by
  change cecFrontDoorPairModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact cecFdFlatMod_fns_eq.symm

theorem cecFd_link :
    checkLinkList x64Layout Oracle.Amd64.FrontDoor.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `cecFrontDoorPairModule` (`20` fns, `1` extern, `maxBound = 4096`). -/
@[expose] noncomputable def cecFdLC :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      cecFrontDoorPairModule Oracle.Amd64.FrontDoor.ext [] 0 4096 :=
  LinkedCert.ofSegs [cert] cecFd_fns_eq cecFd_link

end LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor
