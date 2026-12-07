/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.FrontDoor19Flat
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19

/-!
# CEC AIGER 1.9 Front-Door Segment Certificate (`Cec.Build.Arm64.FrontDoor19`)

Certifies all `28` C0 functions of `cecFd19PairModule` against `Oracle.Arm64.FrontDoor19.ext`
(sole extern `cec_check_bytes`, bound `1904` B) on AAPCS64 Arm64 (`maxBound = 4096`, `0`
`Spill`/`Live` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Cec.Build
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Cec.Build.cecFd19FlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19.hints)
  (ext := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 4096) (pruneExt := true)

theorem cecFd19_fns_eq : cecFd19PairModule.fns = SegChunks.allFns [cert] := by
  change cecFd19PairModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact cecFd19FlatMod_fns_eq.symm

theorem cecFd19_link :
    checkLinkList armLayout Oracle.Arm64.FrontDoor19.ext
      (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `cecFd19PairModule` (`28` fns, `1` extern, `maxBound = 4096`). -/
@[expose] noncomputable def cecFd19LC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      cecFd19PairModule Oracle.Arm64.FrontDoor19.ext [] 0 4096 :=
  LinkedCert.ofSegs [cert] cecFd19_fns_eq cecFd19_link

end LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19
