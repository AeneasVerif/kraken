module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorEmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab

/-! Kernel-checked linked binary certificate for standalone Amd64 CEC FrontDoor. -/

namespace LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorLinked

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Cec.FrontDoor.Link LeanQbe.T.Examples.Cec.FrontDoor.Src.Module

public section

def_append_linked_cert
  (isa := x64Isa) (target := x64Target) (layout := x64Layout)
  (legalTarget := x64LegalTarget) (labelClean := x64LabelClean)
  (ext := ([] : List (SigEntry × Nat))) (maxBound := 4096)
  (mod := cecFdMod) (modExpr := cecFrontDoorLinkedMod)
  (prevMod := Linked.cecMod) (segMod := cecFrontDoorPairModule)
  (prevCert := Linked.cecCert) (segCert := FrontDoor.cecFdLC)
  (cert := cecFdCert) (hFns := h_cecFd_fns) (hLink := h_cecFd_link)
  (pfx := cecFd) (emitFns := FrontDoorEmitData.fns) (emitHints := FrontDoorEmitData.hints)
  (entrySym := "cec_check_aiger_pair") (exactBound := 2104)
  hints by
    dsimp only [FrontDoorEmitData.hints, cecFdCert, LinkedCert.append]
    rw [CertHelpers.chunksHints_append, ← Linked.cec_hints_eq]
    kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor

end

end LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorLinked
