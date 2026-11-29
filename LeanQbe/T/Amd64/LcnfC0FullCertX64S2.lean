/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.LeanLCNF.LcnfC0FullFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle

/-!
# `rtC0CoreMod` SysV x64 Certificate Slice S2 (`[15, 30)`)

Staged `seg_cert!` compilation certificate (`rtC0SegS2`) for 15 fns of
`LeanQbe.T.LeanLCNF.rtC0CoreMod.fns` on `x64Target` using precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T LeanQbe.T.LeanLCNF
open scoped LeanQbe.T

seg_cert! rtC0SegS2 x64Target x64Layout x64LegalTarget x64LabelClean
  ((rtC0CoreFlatMod.fns.drop 15).take 15)
  (hints := (LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle.hints.drop 15).take 15)
  (ext := LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle.allExt.drop 65)
  (exits := ["lcnf_panic"]) (nX := 64) (chunkSize := 8) (maxDirs := 450)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64
