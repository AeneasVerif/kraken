/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEntry
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S15` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S15

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

def_kb_hints_slice
  (target := x64Target) (oracle := Bitblast.Build.Oracle.Amd64.Core) (offset := 0)
  (counts := [11, 11, 11, 11, 11, 8])
  (segs := [Bitblast.Build.Amd64.Core.S0.cert,
     Bitblast.Build.Amd64.Core.S1.cert,
     Bitblast.Build.Amd64.Core.S2.cert,
     Bitblast.Build.Amd64.Core.S3.cert,
     Bitblast.Build.Amd64.Core.S4.cert,
     Bitblast.Build.Amd64.Core.S5.cert])
  (segsExpr := Bitblast.Build.Amd64.Core.allSegs)
  (thm := core_hints_eq)

theorem kEntry_hints_eq :
    Bitblast.Build.Oracle.Amd64.KEntry.hints =
      chunksHints (SegChunks.allChunks [Bitblast.Build.Amd64.KEntry.cert]) := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.KEntry

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S15
