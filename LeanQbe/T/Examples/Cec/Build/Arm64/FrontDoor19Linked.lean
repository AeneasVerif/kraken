module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.Cec.FrontDoor19.Link
public import LeanQbe.T.Examples.Cec.Build.Arm64.Linked
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19EmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab

/-! Kernel-checked linked binary certificate for standalone Arm64 CEC FrontDoor19. -/

namespace LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19Linked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Cec.FrontDoor19.Link LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module

public section

def_append_linked_cert
  (isa := armIsa) (target := armTarget) (layout := armLayout)
  (legalTarget := armLegalTarget) (labelClean := armLabelClean)
  (ext := ([] : List (SigEntry × Nat))) (maxBound := 4096)
  (mod := cecFd19Mod) (modExpr := cecFd19LinkedMod)
  (prevMod := Linked.cecMod) (segMod := cecFd19PairModule)
  (prevCert := Linked.cecCert) (segCert := FrontDoor19.cecFd19LC)
  (cert := cecFd19Cert) (hFns := h_cecFd19_fns) (hLink := h_cecFd19_link)
  (pfx := cecFd19) (emitFns := FrontDoor19EmitData.fns) (emitHints := FrontDoor19EmitData.hints)
  (entrySym := "cec_check_aiger19_pair") (exactBound := 1952)
  (boundLe2048 := cecFd19_bound_le_2048)
  hints by
    dsimp only [FrontDoor19EmitData.hints, cecFd19Cert, LinkedCert.append]
    rw [CertHelpers.chunksHints_append, ← Linked.cec_hints_eq]
    kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19

end

end LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19Linked
