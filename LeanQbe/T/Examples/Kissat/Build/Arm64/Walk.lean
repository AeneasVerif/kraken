module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Walk
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk

/-!
# Declarative Subsystem Cert `Walk` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Walk

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Walk.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_walk_enter_dense",
    "kissat_walk_collect_clauses",
    "kissat_walk_connect_occurrences",
    "kissat_walk_pick_literal",
    "kissat_walk_flip_literal",
    "kissat_walk_run",
    "kissat_warmup",
    "kissat_rephase"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Walk
