/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab
import LeanQbe.T.Amd64.KissatFidelityObj
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Kissat + Bitblast` (SysV x64)

Assembles `kbCert := (Full.fullCert.append Core.coreLC).append KEntry.kEntryLC` with zero Kissat
recompilation and links it directly to computable `KEmitData.{fns, hints}` (`kb_emit_eq`), closing
`emit_asm` Gap #1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.LinkedElab

def_kb_linked_cert
  (arch := Amd64)
  (isa := x64Isa)
  (target := x64Target)
  (layout := x64Layout)
  (legalTarget := x64LegalTarget)
  (labelClean := x64LabelClean)
  (dirSize := x64DirSize)
  (kissatHintsEq := LeanQbe.T.Amd64.KissatFidelityObj.fid_x64_hints_eq)

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
