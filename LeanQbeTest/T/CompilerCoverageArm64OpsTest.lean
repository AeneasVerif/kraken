module

import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Arm64.TargLemmas
import LeanQbeTest.T.CompilerCoverageFixture
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.CompilerCoverageFixture
meta import LeanQbe.T.MainHints

/-!
# AAPCS64 Arm64 Compiler Coverage Ops & Parity Test (`CompilerCoverageArm64OpsTest`)

Compiles `covArm64OpsMod` (shared scalar/cmp/bool/select ops + Arm64 `rbit`/`udiv0`/`sdiv0`)
via BOTH `compile_linked_chunks! ... (flat := false)` and `(flat := true)` on `armTarget`,
verifying `TFlat.supportsSource armLegalTarget` (`rbit`/`udiv0`/`sdiv0` accepted, float/bitcast
rejected), kernel `code = rfl` and `bounds = rfl` parity, and `<= std3` axioms.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CompilerCoverageArm64OpsTest

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.CompilerCoverage

theorem arm64_bitops_supportsSource :
    TFlat.supportsSource armLegalTarget (reifyFunc fnArm64BitOps.body) = true ∧
      TFlat.supportsSource armLegalTarget (reifyFunc fnLegalFloatBitcast.body) = false := by
  decide +kernel

linked_seg_cert! covArm64OpsLeg armTarget armLayout armLegalTarget armLabelClean
  (covArm64OpsSrcMod.optInlinePolicy {}) (hints := live) (chunkSize := 32)

linked_seg_cert! covArm64OpsFlat armTarget armLayout armLegalTarget armLabelClean
  covArm64OpsMod (hints := live) (chunkSize := 32)

theorem arm64_ops_code_eq : covArm64OpsLeg.code = covArm64OpsFlat.code := rfl

theorem arm64_ops_bounds_eq : covArm64OpsLeg.bounds = covArm64OpsFlat.bounds := rfl

noncomputable def covArm64OpsFlatCast :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      (covArm64OpsSrcMod.optInlinePolicy {}) [] [] 0 2048 :=
  covArm64OpsFlat.castModule covArm64OpsMod.eq

#assert_std3 arm64_bitops_supportsSource
#assert_std3 arm64_ops_code_eq
#assert_std3 arm64_ops_bounds_eq
#assert_std3 covArm64OpsLeg
#assert_std3 covArm64OpsFlat
#assert_std3 covArm64OpsFlatCast

end LeanQbeTest.T.CompilerCoverageArm64OpsTest