/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab
import LeanQbe.T.Arm64.KissatFidelityObj
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Kissat + Bitblast` (AAPCS64 Arm64)

Assembles `kbCert := (Full.fullCert.append Core.coreLC).append KEntry.kEntryLC` with zero Kissat
recompilation and links it directly to computable `KEmitData.{fns, hints}` (`kb_emit_eq`), closing
`emit_asm` Gap #1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.LinkedElab

def_kb_linked_cert
  (arch := Arm64)
  (isa := armIsa)
  (target := armTarget)
  (layout := armLayout)
  (legalTarget := armLegalTarget)
  (labelClean := armLabelClean)
  (dirSize := armDirSize)
  (kissatHintsEq := LeanQbe.T.Arm64.KissatFidelityObj.fid_arm64_hints_eq)

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
