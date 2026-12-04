/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.FlatArt
public import LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art

/-!
# CEC v2 Hybrid Art Bridge Certificate (`Cec.Build.Amd64.Art`)

Certifies all `11` C0 functions of `Cec.Build.cecArtModule` (`cec_art_fns`) against
`Oracle.Amd64.Art.ext` (`8` CEC Core externs + `arisca_full_solve_and_check_aig`) on SysV x64
(`maxBound = 34816`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Amd64.Art

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Cec.Build
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Cec.Build.cecArtFlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art.hints)
  (ext := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 34816) (pruneExt := true)

theorem cecArt_fns_eq : cecArtModule.fns = SegChunks.allFns [cert] := by
  change cecArtModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact cecArtFlatMod_fns_eq.symm

theorem cecArt_link :
    checkLinkList x64Layout Oracle.Amd64.Art.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `cecArtModule` (`11` fns, `9` externs, `maxBound = 34816`). -/
@[expose] noncomputable def cecArtLC :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      cecArtModule Oracle.Amd64.Art.ext [] 0 34816 :=
  LinkedCert.ofSegs [cert] cecArt_fns_eq cecArt_link

end LeanQbe.T.Examples.Cec.Build.Amd64.Art
