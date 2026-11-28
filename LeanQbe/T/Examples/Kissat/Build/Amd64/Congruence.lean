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
    "full_cong_equiv_fold",
    "full_cong_has_clause_k",
    "full_cong_extract_xor_k",
    "full_cong_extract_binaries",
    "full_cong_find_units_equivs",
    "full_cong_extract_and_clause_fid",
    "full_cong_extract_from_fid",
    "full_cong_eval_gate",
    "full_cong_worklist",
    "full_cong_fwd_subsume",
    "full_cong_copy_condbin_m7",
    "full_cong_extract_condeq_m7",
    "full_cong_extract_ite_all_m7",
    "full_congruence_dense"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence
