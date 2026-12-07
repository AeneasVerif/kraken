module

import LeanQbe.T.MainCertSeg
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Arm64.TargLemmas
import LeanQbeTest.T.CompilerCoverageFixture
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.CompilerCoverageFixture
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints

/-!
# AAPCS64 Arm64 Compiler Coverage Opt/Ctrl & Parity Test (`CompilerCoverageArm64OptTest`)

Compiles `covOptMod` (control-flow/syntax constructors + every `MainFlat.lean` optimization gate)
via BOTH `compile_linked_chunks! ... (flat := false)` and `(flat := true)` on `armTarget`,
verifying `MainFlat` gate triggers under `armLegalTarget`, kernel `code = rfl` and `bounds = rfl`
parity, exported `MainFlat` closure audit (`auditMainFlatClosure`), and `<= std3` axioms.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CompilerCoverageArm64OptTest

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.CompilerCoverage

theorem arm64_straight_gates :
    let st := midAt armLegalTarget fnOptStraight.as (reifyFunc fnOptStraight.body)
    (!(tflatEq st.tf0c st.tfDiv) && !(tflatEq st.tfPreMem st.tfMem) &&
      !(tflatEq st.tfGvn st.tfAssB) && !(tflatEq st.tfMidSimp st.tfDle)) = true := by
  decide +kernel

linked_seg_cert! covArm64OptLeg armTarget armLayout armLegalTarget armLabelClean
  (covOptSrcMod.optInlinePolicy covPol) (hints := live)
  (ext := [(⟨"cov_ext", [i64], [i64]⟩, 0)]) (exits := ["cov_ext_exit"]) (chunkSize := 32)

linked_seg_cert! covArm64OptFlat armTarget armLayout armLegalTarget armLabelClean
  covOptMod (hints := live) (ext := [(⟨"cov_ext", [i64], [i64]⟩, 0)])
  (exits := ["cov_ext_exit"]) (chunkSize := 32)

theorem arm64_opt_code_eq : covArm64OptLeg.code = covArm64OptFlat.code := rfl

theorem arm64_opt_bounds_eq : covArm64OptLeg.bounds = covArm64OptFlat.bounds := rfl

noncomputable def covArm64OptFlatCast :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      (covOptSrcMod.optInlinePolicy covPol)
      [(⟨"cov_ext", [i64], [i64]⟩, 0)] ["cov_ext_exit"] 0 2048 :=
  covArm64OptFlat.castModule covOptMod.eq

#print axioms arm64_straight_gates
#print axioms arm64_opt_code_eq
#print axioms arm64_opt_bounds_eq
#print axioms covArm64OptLeg
#print axioms covArm64OptFlat
#print axioms covArm64OptFlatCast

end LeanQbeTest.T.CompilerCoverageArm64OptTest