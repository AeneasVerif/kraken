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
# `rtC0CoreMod` SysV x64 Certificate Slice S3 (`[30, 35)`)

Staged `seg_cert!` compilation certificate (`rtC0SegS3`) for non-excluded fns in [30, 35) of
`LeanQbe.T.LeanLCNF.rtC0CoreMod.fns` on `x64Target` using precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T LeanQbe.T.LeanLCNF
open scoped LeanQbe.T

seg_cert! rtC0SegS3 x64Target x64Layout x64LegalTarget x64LabelClean
  ((rtC0CoreFlatMod.fns.drop 30).take 5)
  (hints := (LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle.hints.drop 30).take 5)
  (ext := LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle.allExt.drop 50)
  (exclude := ["bn_nat_pow", "lcnf_nat_arith", "lcnf_nat_bits"])
  (exits := ["lcnf_panic"]) (nX := 64) (chunkSize := 8) (maxDirs := 450)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64
