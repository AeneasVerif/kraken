/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S15` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

def_kb_hints_slice
  (target := armTarget) (oracle := Bitblast.Build.Oracle.Arm64.Core) (offset := 0)
  (counts := [11, 11, 11, 11, 11, 8])
  (segs := [Bitblast.Build.Arm64.Core.S0.cert,
     Bitblast.Build.Arm64.Core.S1.cert,
     Bitblast.Build.Arm64.Core.S2.cert,
     Bitblast.Build.Arm64.Core.S3.cert,
     Bitblast.Build.Arm64.Core.S4.cert,
     Bitblast.Build.Arm64.Core.S5.cert])
  (segsExpr := Bitblast.Build.Arm64.Core.allSegs)
  (thm := core_hints_eq)

theorem kEntry_hints_eq :
    Bitblast.Build.Oracle.Arm64.KEntry.hints =
      chunksHints (SegChunks.allChunks [Bitblast.Build.Arm64.KEntry.cert]) := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15
