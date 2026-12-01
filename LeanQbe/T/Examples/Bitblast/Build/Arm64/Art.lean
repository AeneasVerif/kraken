/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.ArtFlat
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art

/-!
# `ArtSolver` Bridge Certificate (`Bitblast.Build.Arm64.Art`)

Certifies the `4` C0 bridge functions of `ArtSolver.bvAriscaModule` (`bv_check_miter_root`,
`bv_eval_miter_with_retry`, `bv_fill_miter_olit`, `bv_solve_bytes_arisca`) against
`Oracle.Arm64.Art.ext` (`bbCore` + `arisca_full_solve_and_check_aig` callees).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.Art

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Bitblast.Src
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Bitblast.Build.bvAriscaFlatMod.fns
  (hints := LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art.hints)
  (ext := LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true)

theorem art_fns_eq : ArtSolver.bvAriscaModule.fns = SegChunks.allFns [cert] := by
  change ArtSolver.bvAriscaModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact bvAriscaFlatMod_fns_eq.symm

theorem art_link :
    checkLinkList armLayout Oracle.Arm64.Art.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `ArtSolver.bvAriscaModule` (`4` fns, `maxBound = 32768`). -/
@[expose] noncomputable def artLC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      ArtSolver.bvAriscaModule Oracle.Arm64.Art.ext [] 0 32768 :=
  LinkedCert.ofSegs [cert] art_fns_eq art_link

end LeanQbe.T.Examples.Bitblast.Build.Arm64.Art
