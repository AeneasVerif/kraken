module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Congruence
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

/-!
# Declarative Subsystem Cert `Congruence` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Congruence.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_congruence_merge",
    "kissat_congruence_unit_fold",
    "kissat_congruence_equiv_fold",
    "kissat_congruence_eval_equiv",
    "kissat_congruence_has_clause_k",
    "kissat_congruence_extract_xor_k",
    "kissat_congruence_try_xor_ite",
    "kissat_congruence_count_binaries",
    "kissat_congruence_match_binary",
    "kissat_congruence_sort_lex_pairs",
    "kissat_congruence_extract_binaries",
    "kissat_congruence_find_units_equivs",
    "kissat_congruence_extract_and_clause",
    "kissat_congruence_extract_gates",
    "kissat_congruence_match_and",
    "kissat_congruence_match_xor",
    "kissat_congruence_eval_gate",
    "kissat_congruence_worklist_extract",
    "kissat_congruence_worklist_merge",
    "kissat_congruence_sort_pairs",
    "kissat_congruence_forward_subsume",
    "kissat_congruence_u64_sort",
    "kissat_congruence_copy_condbin",
    "kissat_congruence_extract_condeq",
    "kissat_congruence_merge_condeq",
    "kissat_congruence_extract_ites",
    "kissat_cong_save_clear_bins",
    "kissat_cong_restore_bins",
    "kissat_congruence"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence
