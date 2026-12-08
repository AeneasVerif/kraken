module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.Cec.Bmc.Link
public import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
public import LeanQbe.T.Examples.Cec.Build.Amd64.Bmc
public import LeanQbe.T.Examples.Cec.Build.Amd64.BmcEmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab

/-! Kernel-checked linked binary certificate for standalone Amd64 AIGER 1.9 BMC. -/

namespace LeanQbe.T.Examples.Cec.Build.Amd64.BmcLinked

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Cec.Bmc.Link LeanQbe.T.Examples.Cec.Bmc.Src.Module

public section

def_append_linked_cert
  (isa := x64Isa) (target := x64Target) (layout := x64Layout)
  (legalTarget := x64LegalTarget) (labelClean := x64LabelClean)
  (ext := ([] : List (SigEntry × Nat))) (maxBound := 4096)
  (mod := bmcMod) (modExpr := aigBmcLinkedMod)
  (prevMod := Linked.cecMod) (segMod := aigBmcModule)
  (prevCert := Linked.cecCert) (segCert := Bmc.aigBmcLC)
  (cert := bmcCert) (hFns := h_bmc_fns) (hLink := h_bmc_link)
  (pfx := bmc) (emitFns := BmcEmitData.fns) (emitHints := BmcEmitData.hints)
  (entrySym := "aig_bmc") (exactBound := 2104)
  hints by
    dsimp only [BmcEmitData.hints, bmcCert, LinkedCert.append]
    rw [CertHelpers.chunksHints_append, ← Linked.cec_hints_eq]
    kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Bmc

end

end LeanQbe.T.Examples.Cec.Build.Amd64.BmcLinked
