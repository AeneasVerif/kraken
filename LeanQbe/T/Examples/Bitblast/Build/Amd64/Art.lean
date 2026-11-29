/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.ArtFlat
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art

/-!
# `ArtSolver` Bridge Certificate (`Bitblast.Build.Amd64.Art`)

Certifies the `6` C0 bridge functions of `ArtSolver.artSolverModule` (`bv_write_u32_le`,
`bv_check_miter_root`, `bv_eval_miter_with_retry`, `bv_bitblast_to_amit`, `bv_solve_bytes_art`,
`arisca_check_amit_bytes`) against `Oracle.Amd64.Art.ext` (`bbCore` + `Arisca` callees).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.Art

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Bitblast.Src
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Bitblast.Build.artFlatMod.fns
  (hints := LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art.hints)
  (ext := LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (pruneExt := true)

theorem art_fns_eq : ArtSolver.artSolverModule.fns = SegChunks.allFns [cert] := by
  change ArtSolver.artSolverModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact artFlatMod_fns_eq.symm

theorem art_link :
    checkLinkList x64Layout Oracle.Amd64.Art.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `ArtSolver.artSolverModule` (`6` fns, `maxBound = 2048`). -/
@[expose] noncomputable def artLC :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      ArtSolver.artSolverModule Oracle.Amd64.Art.ext [] 0 2048 :=
  LinkedCert.ofSegs [cert] art_fns_eq art_link

end LeanQbe.T.Examples.Bitblast.Build.Amd64.Art
