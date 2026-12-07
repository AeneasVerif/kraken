module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Dense
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

/-!
# Declarative Subsystem Cert `Dense` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Dense

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Dense.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_enter_dense_mode_opts",
    "kissat_dense_propagate_literal",
    "kissat_dense_flush_units"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Dense
