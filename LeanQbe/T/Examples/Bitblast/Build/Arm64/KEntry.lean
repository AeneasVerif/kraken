/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Flat
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry

/-!
# Kissat-Backed Bitblast Entry Certificate (`Bitblast.Build.Arm64.KEntry`)

Certifies the single entry function `"bv_solve_bytes"` (`Split.bbKEntryModule`) against
`Oracle.Arm64.KEntry.ext` (`bv_*` callees from `Core` + `kissat_solve_bytes` from `Kissat`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Src.Split
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  (LeanQbe.T.Examples.Bitblast.Build.bitblastFlatMod.fns.drop 63)
  (hints := LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints)
  (ext := LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (pruneExt := true)

theorem kEntry_fns_eq : bbKEntryModule.fns = SegChunks.allFns [cert] := by
  change [bvSolveBytesFn] = cert.fns ++ []
  rw [List.append_nil, bvSolveBytesFn_eq_drop, ← bitblastModule_fns, ← bitblastFlatMod_fns_eq]
  rfl

theorem kEntry_link :
    checkLinkList armLayout Oracle.Arm64.KEntry.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- Single-function `LinkedCert` for `bbKEntryModule` (`bv_solve_bytes`, `maxBound = 2048`). -/
@[expose] noncomputable def kEntryLC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      bbKEntryModule Oracle.Arm64.KEntry.ext [] 0 2048 :=
  LinkedCert.ofSegs [cert] kEntry_fns_eq kEntry_link

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry
