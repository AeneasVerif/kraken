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
meta import LeanQbe.T.MainHints

/-!
# SysV x64 Compiler Coverage Ops/SIMD & Parity Test (`CompilerCoverageX64OpsTest`)

Compiles `covX64OpsMod` (shared scalar/cmp/bool/select ops + x64 `clz`/`cls`/`ctz`/`popcnt` +
128/256-bit SIMD + `v4f32` float ops) via BOTH `compile_linked_chunks! ... (flat := false)` and
`(flat := true)` on `x64Target`, verifying `TFlat.supportsSource x64LegalTarget` on scalar
`f32`/`f64`/`fcvt`/cross-type `bitcast`, kernel `code = rfl` and `bounds = rfl` parity, and
`<= std3` axioms.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CompilerCoverageX64OpsTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.CompilerCoverage

theorem x64_float_bitcast_supportsSource :
    TFlat.supportsSource x64LegalTarget (reifyFunc fnX64Float32Bitcast.body) = true := by
  decide +kernel

linked_seg_cert! covX64OpsLeg x64Target x64Layout x64LegalTarget x64LabelClean
  (covX64OpsSrcMod.optInlinePolicy {}) (hints := live) (chunkSize := 32)

linked_seg_cert! covX64OpsFlat x64Target x64Layout x64LegalTarget x64LabelClean
  covX64OpsMod (hints := live) (chunkSize := 32)

theorem x64_ops_code_eq : covX64OpsLeg.code = covX64OpsFlat.code := rfl

theorem x64_ops_bounds_eq : covX64OpsLeg.bounds = covX64OpsFlat.bounds := rfl

noncomputable def covX64OpsFlatCast :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (covX64OpsSrcMod.optInlinePolicy {}) [] [] 0 2048 :=
  covX64OpsFlat.castModule covX64OpsMod.eq

#assert_std3 x64_float_bitcast_supportsSource
#assert_std3 x64_ops_code_eq
#assert_std3 x64_ops_bounds_eq
#assert_std3 covX64OpsLeg
#assert_std3 covX64OpsFlat
#assert_std3 covX64OpsFlatCast

end LeanQbeTest.T.CompilerCoverageX64OpsTest