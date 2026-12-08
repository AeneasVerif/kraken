module

import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Amd64.TargLemmas
import LeanQbeTest.T.CompilerCoverageFixture
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.CompilerCoverageFixture
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints

/-!
# SysV x64 Compiler Coverage Opt/Ctrl & Parity Test (`CompilerCoverageX64OptTest`)

Compiles `covOptMod` (control-flow/syntax constructors + every `MainFlat.lean` optimization gate)
via BOTH `compile_linked_chunks! ... (flat := false)` and `(flat := true)` on `x64Target`,
verifying exact kernel `code = rfl` and `bounds = rfl` parity, exported `MainFlat` closure
audit (`auditMainFlatClosure`), and `<= std3` axioms.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CompilerCoverageX64OptTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.CompilerCoverage

linked_seg_cert! covX64OptLeg x64Target x64Layout x64LegalTarget x64LabelClean
  (covOptSrcMod.optInlinePolicy covPol) (hints := live)
  (ext := [(⟨"cov_ext", [i64], [i64]⟩, 0)]) (exits := ["cov_ext_exit"]) (chunkSize := 32)

linked_seg_cert! covX64OptFlat x64Target x64Layout x64LegalTarget x64LabelClean
  covOptMod (hints := live) (ext := [(⟨"cov_ext", [i64], [i64]⟩, 0)])
  (exits := ["cov_ext_exit"]) (chunkSize := 32)

theorem x64_opt_code_eq : covX64OptLeg.code = covX64OptFlat.code := rfl

theorem x64_opt_bounds_eq : covX64OptLeg.bounds = covX64OptFlat.bounds := rfl

noncomputable def covX64OptFlatCast :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (covOptSrcMod.optInlinePolicy covPol)
      [(⟨"cov_ext", [i64], [i64]⟩, 0)] ["cov_ext_exit"] 0 2048 :=
  covX64OptFlat.castModule covOptMod.eq

#assert_std3 x64_opt_code_eq
#assert_std3 x64_opt_bounds_eq
#assert_std3 covX64OptLeg
#assert_std3 covX64OptFlat
#assert_std3 covX64OptFlatCast

end LeanQbeTest.T.CompilerCoverageX64OptTest