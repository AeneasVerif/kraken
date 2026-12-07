module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Lucky
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

/-!
# Declarative Subsystem Cert `Lucky` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Lucky.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := ["kissat_lucky_order", "kissat_lucky_polar"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky
