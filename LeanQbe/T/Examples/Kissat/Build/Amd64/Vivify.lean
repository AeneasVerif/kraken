module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Vivify
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify

/-!
# Declarative Subsystem Cert `Vivify` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Vivify.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "full_viv_simplify_m6",
    "full_viv_commit_m6",
    "full_viv_deduce_m6",
    "full_viv_inst_m6",
    "full_viv_clause_m6",
    "full_viv_sort2_fid",
    "full_viv_sort_fid",
    "full_vivify_tier_m6_hdr"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify
