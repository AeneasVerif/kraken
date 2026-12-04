module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSlices
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
public import LeanQbe.T.Examples.Cec.HybLink
public import LeanQbe.T.Examples.Cec.Build.HybHelpers
public import LeanQbe.T.Examples.Cec.Build.Arm64.Core
public import LeanQbe.T.Examples.Cec.Build.Arm64.Art
public import LeanQbe.T.Examples.Cec.Build.Arm64.HybEmitData
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab

/-! Kernel-checked linked binary certificate for Arm64 hybrid Bitblast+ARiSCA+Kissat CEC. -/

namespace LeanQbe.T.Examples.Cec.Build.Arm64.HybLinked

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Build

public section

def_hyb_linked_cert
  (isa := armIsa) (target := armTarget) (layout := armLayout)
  (legalTarget := armLegalTarget) (labelClean := armLabelClean)
  (baCert := Bitblast.Build.Arm64.ALinked.baCert)
  (baMod := Bitblast.Build.Arm64.ALinked.baMod)
  (baExt := Bitblast.Build.Arm64.ALinked.baExt)
  (baHintsEq := Bitblast.Build.Arm64.ALinked.ba_hints_eq)
  (fullCert := Kissat.Build.Arm64.Full.fullCert)
  (fullInlMod := Kissat.Build.Arm64.Full.inlMod)
  (kissatHintsEq := Bitblast.Build.Arm64.KLinked.h_kissat_hints)
  (coreLC := Core.cecCoreLC)
  (coreOracle := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core)
  (artLC := Art.cecArtLC)
  (artOracle := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art)
  (emitFns := HybEmitData.fns) (emitHints := HybEmitData.hints)
  (exactBound := 31120)

end

end LeanQbe.T.Examples.Cec.Build.Arm64.HybLinked
