/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.FlatArt
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art

/-!
# CEC v2 Hybrid Art Bridge Certificate (`Cec.Build.Arm64.Art`)

Certifies all `14` C0 functions of `Cec.Build.cecArtModule` (`cec_art_fns`) against
`Oracle.Arm64.Art.ext` (`8` CEC Core externs + `arisca_full_solve_and_check_aig`) on AAPCS64
Arm64 (`maxBound = 34816`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.Art

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Cec.Build
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Cec.Build.cecArtFlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art.hints)
  (ext := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 34816) (pruneExt := true)

theorem cecArt_fns_eq : cecArtModule.fns = SegChunks.allFns [cert] := by
  change cecArtModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact cecArtFlatMod_fns_eq.symm

theorem cecArt_link :
    checkLinkList armLayout Oracle.Arm64.Art.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `cecArtModule` (`14` fns, `9` externs, `maxBound = 34816`). -/
@[expose] noncomputable def cecArtLC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      cecArtModule Oracle.Arm64.Art.ext [] 0 34816 :=
  LinkedCert.ofSegs [cert] cecArt_fns_eq cecArt_link

end LeanQbe.T.Examples.Cec.Build.Arm64.Art
