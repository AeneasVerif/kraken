module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Congruence
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

/-!
# Declarative Subsystem Cert `Congruence` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Congruence.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_congruence_equiv_fold",
    "kissat_congruence_has_clause_k",
    "kissat_congruence_extract_xor_k",
    "kissat_congruence_extract_binaries",
    "kissat_congruence_find_units_equivs",
    "kissat_congruence_extract_and_clause",
    "kissat_congruence_extract_gates",
    "kissat_congruence_eval_gate",
    "kissat_congruence_worklist",
    "kissat_congruence_forward_subsume",
    "kissat_congruence_copy_condbin",
    "kissat_congruence_extract_condeq",
    "kissat_congruence_extract_ites",
    "kissat_congruence"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence
