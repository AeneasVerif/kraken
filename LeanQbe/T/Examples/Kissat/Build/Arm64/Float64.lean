module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Float64
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64

/-!
# Declarative Subsystem Cert `Float64` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Float64

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Float64.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := ["f64u_mul", "f64u_div", "f64u_inv_u64", "f64u_log10_u64"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Float64
