/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.LeanLCNF.LcnfC0FullFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle

/-!
# `rtC0CoreMod` AAPCS64 Arm64 Certificate Slice S4 (`[35, 39)`)

Staged `seg_cert!` compilation certificate (`rtC0Arm64SegS4`) for non-excluded fns in [35, 39) of
`LeanQbe.T.LeanLCNF.rtC0CoreMod.fns` on `armTarget` using precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T LeanQbe.T.LeanLCNF
open scoped LeanQbe.T

seg_cert! rtC0Arm64SegS4 armTarget armLayout armLegalTarget armLabelClean
  ((rtC0CoreFlatMod.fns.drop 35).take 4)
  (hints := (LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle.hints.drop 35).take 4)
  (ext := LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle.allExt.drop 45)
  (exclude := ["lcnf_int_conv", "lcnf_int_addsub_cmp", "lcnf_int_muldiv"])
  (exits := ["lcnf_panic"]) (nX := 64) (chunkSize := 8) (maxDirs := 450)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Arm64
