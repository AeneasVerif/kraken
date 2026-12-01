/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.Flat
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core

/-!
# CEC v2 Core Certificate (`Cec.Build.Amd64.Core`)

Certifies all `35` C0 functions of `Cec.Src.Module.cecCoreModule` against
`Oracle.Amd64.Core.ext` (`6` Bitblast Core + `6` Kissat/Kitten externs from
`KLinked.kbCoreCert.bounds`) on SysV x64 (`maxBound = 4096`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Amd64.Core

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Cec.Build
open LeanQbe.T.Examples.Cec.Src.Module
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Cec.Build.cecFlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.hints)
  (ext := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 4096) (pruneExt := true)

theorem cecCore_fns_eq : cecCoreModule.fns = SegChunks.allFns [cert] := by
  change cecCoreModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact cecFlatMod_fns_eq.symm

theorem cecCore_link :
    checkLinkList x64Layout Oracle.Amd64.Core.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `cecCoreModule` (`35` fns, `12` externs, `maxBound = 4096`). -/
@[expose] noncomputable def cecCoreLC :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      cecCoreModule Oracle.Amd64.Core.ext [] 0 4096 :=
  LinkedCert.ofSegs [cert] cecCore_fns_eq cecCore_link

end LeanQbe.T.Examples.Cec.Build.Amd64.Core
