module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Build.Arm64.Core
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-! Kernel-checked linked binary certificate for standalone Arm64 CEC. -/

namespace LeanQbe.T.Examples.Cec.Build.Arm64.Linked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Cec.KissatLink LeanQbe.T.Examples.Cec.Src.Module

public section

def_append_linked_cert
  (isa := armIsa) (target := armTarget) (layout := armLayout)
  (legalTarget := armLegalTarget) (labelClean := armLabelClean)
  (ext := ([] : List (SigEntry × Nat))) (maxBound := 4096)
  (mod := cecMod) (modExpr := cecPlanLinkedMod)
  (prevMod := Bitblast.Build.Arm64.KLinked.kbCoreMod) (segMod := cecCoreModule)
  (prevCert := Bitblast.Build.Arm64.KLinked.kbCoreCert) (segCert := Core.cecCoreLC)
  (cert := cecCert) (hFns := h_cec_fns) (hLink := h_cec_link)
  (pfx := cec) (emitFns := EmitData.fns) (emitHints := EmitData.hints)
  (entrySym := "cec_check_bytes") (exactBound := 1824)
  (boundLe2048 := cec_bound_le_2048)
  hints by
    dsimp only [EmitData.hints, cecCert, LinkedCert.append,
      Bitblast.Build.Arm64.KLinked.kbCoreCert, Bitblast.Build.Arm64.Core.coreLC,
      LinkedCert.ofSegs]
    rw [CertHelpers.chunksHints_append, CertHelpers.chunksHints_append,
      ← Bitblast.Build.Arm64.KLinked.h_kissat_hints,
      ← Bitblast.Build.Arm64.KHints.S15.core_hints_eq]
    kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

end

end LeanQbe.T.Examples.Cec.Build.Arm64.Linked
