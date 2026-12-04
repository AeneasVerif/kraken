module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSlices
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
public import LeanQbe.T.Examples.Cec.HybLink
public import LeanQbe.T.Examples.Cec.Build.HybHelpers
public import LeanQbe.T.Examples.Cec.Build.Amd64.Core
public import LeanQbe.T.Examples.Cec.Build.Amd64.Art
public import LeanQbe.T.Examples.Cec.Build.Amd64.HybEmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab

/-! Kernel-checked linked binary certificate for Amd64 hybrid Bitblast+ARiSCA+Kissat CEC. -/

namespace LeanQbe.T.Examples.Cec.Build.Amd64.HybLinked

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Build

public section

def_hyb_linked_cert
  (isa := x64Isa) (target := x64Target) (layout := x64Layout)
  (legalTarget := x64LegalTarget) (labelClean := x64LabelClean)
  (baCert := Bitblast.Build.Amd64.ALinked.baCert)
  (baMod := Bitblast.Build.Amd64.ALinked.baMod)
  (baExt := Bitblast.Build.Amd64.ALinked.baExt)
  (baHintsEq := Bitblast.Build.Amd64.ALinked.ba_hints_eq)
  (fullCert := Kissat.Build.Amd64.Full.fullCert)
  (fullInlMod := Kissat.Build.Amd64.Full.inlMod)
  (kissatHintsEq := Bitblast.Build.Amd64.KLinked.h_kissat_hints)
  (coreLC := Core.cecCoreLC)
  (coreOracle := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core)
  (artLC := Art.cecArtLC)
  (artOracle := LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art)
  (emitFns := HybEmitData.fns) (emitHints := HybEmitData.hints)
  (exactBound := 31120)

end

end LeanQbe.T.Examples.Cec.Build.Amd64.HybLinked
