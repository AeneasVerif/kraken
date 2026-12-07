module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Kitten
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

/-!
# Declarative Subsystem Cert `Kitten` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Kitten.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kitten_init",
    "kitten_assign",
    "kitten_add_clause",
    "kitten_propagate",
    "kitten_analyze",
    "kitten_record_inconsistent_cid",
    "kitten_compute_failing_cid",
    "kitten_save_core_to_top",
    "kitten_solve",
    "kitten_flip_literal"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten
