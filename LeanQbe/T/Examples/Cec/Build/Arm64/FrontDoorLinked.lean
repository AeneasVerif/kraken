module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.Build.Arm64.Linked
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab

/-! Kernel-checked linked binary certificate for standalone Arm64 CEC FrontDoor. -/

namespace LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Cec.FrontDoor.Link LeanQbe.T.Examples.Cec.FrontDoor.Src.Module

public section

def_append_linked_cert
  (isa := armIsa) (target := armTarget) (layout := armLayout)
  (legalTarget := armLegalTarget) (labelClean := armLabelClean)
  (ext := ([] : List (SigEntry × Nat))) (maxBound := 4096)
  (mod := cecFdMod) (modExpr := cecFrontDoorLinkedMod)
  (prevMod := Linked.cecMod) (segMod := cecFrontDoorPairModule)
  (prevCert := Linked.cecCert) (segCert := FrontDoor.cecFdLC)
  (cert := cecFdCert) (hFns := h_cecFd_fns) (hLink := h_cecFd_link)
  (pfx := cecFd) (emitFns := FrontDoorEmitData.fns) (emitHints := FrontDoorEmitData.hints)
  (entrySym := "cec_check_aiger_pair") (exactBound := 1952)
  (boundLe2048 := cecFd_bound_le_2048)
  hints by
    dsimp only [FrontDoorEmitData.hints, cecFdCert, LinkedCert.append]
    rw [CertHelpers.chunksHints_append, ← Linked.cec_hints_eq]
    kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor

end

end LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
