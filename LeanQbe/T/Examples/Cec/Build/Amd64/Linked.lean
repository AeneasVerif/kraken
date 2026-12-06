module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Build.Amd64.Core
public import LeanQbe.T.Examples.Cec.Build.Amd64.EmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S15

/-! Kernel-checked linked binary certificate for standalone Amd64 CEC. -/

namespace LeanQbe.T.Examples.Cec.Build.Amd64.Linked

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Cec.KissatLink LeanQbe.T.Examples.Cec.Src.Module

public section

def_append_linked_cert
  (isa := x64Isa) (target := x64Target) (layout := x64Layout)
  (legalTarget := x64LegalTarget) (labelClean := x64LabelClean)
  (ext := ([] : List (SigEntry × Nat))) (maxBound := 4096)
  (mod := cecMod) (modExpr := cecPlanLinkedMod)
  (prevMod := Bitblast.Build.Amd64.KLinked.kbCoreMod) (segMod := cecCoreModule)
  (prevCert := Bitblast.Build.Amd64.KLinked.kbCoreCert) (segCert := Core.cecCoreLC)
  (cert := cecCert) (hFns := h_cec_fns) (hLink := h_cec_link)
  (pfx := cec) (emitFns := EmitData.fns) (emitHints := EmitData.hints)
  (entrySym := "cec_check_bytes") (exactBound := 2120)
  hints by
    dsimp only [EmitData.hints, cecCert, LinkedCert.append,
      Bitblast.Build.Amd64.KLinked.kbCoreCert, Bitblast.Build.Amd64.Core.coreLC,
      LinkedCert.ofSegs]
    rw [CertHelpers.chunksHints_append, CertHelpers.chunksHints_append,
      ← Bitblast.Build.Amd64.KLinked.h_kissat_hints,
      ← Bitblast.Build.Amd64.KHints.S15.core_hints_eq]
    kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core

end

end LeanQbe.T.Examples.Cec.Build.Amd64.Linked
