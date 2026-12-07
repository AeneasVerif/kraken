module

import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.TargLemmas
import LeanQbeTest.T.Common.Fixtures
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.MainHints

/-!
# Auto-Computed Prefix Bounds (`eval_prefix_ext!`) Test on AAPCS64 Arm64

Tests `LeanQbe.T.eval_prefix_ext!` across multi-slice `compile_linked_chunks!` calls on
`armTarget` with zero hardcoded stack bounds, linking all slices via `LinkedCert.append` and
checking `checkLinkList armLayout [] fullCert.chunks = true` with zero `Kraken.X64` co-imports.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CertAutoExtArm64Test

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Common.Fixtures

linked_seg_cert! cert1
  armTarget armLayout armLegalTarget armLabelClean slice1Mod
  (hints := live) (chunkSize := 1) (compileExt := true)

abbrev ext1 : List (SigEntry × Nat) := cert1.exportedExt

linked_seg_cert! cert2
  armTarget armLayout armLegalTarget armLabelClean slice2Mod
  (hints := live) (ext := ext1) (chunkSize := 2) (compileExt := true)

abbrev ext2 : List (SigEntry × Nat) := cert2.exportedExt

linked_seg_cert! cert3
  armTarget armLayout armLegalTarget armLabelClean slice3Mod
  (hints := live) (ext := ext2) (maxBound := 1024) (chunkSize := 1)

noncomputable def pref2Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean pref2Mod [] [] 0 2048 :=
  cert1.append cert2 (by exact List.take_add (l := autoFns) (i := 2) (j := 2))
    (by t_kernel_rfl)

noncomputable def fullCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean fullMod [] [] 0 2048 :=
  pref2Cert.append cert3 (by exact (List.take_append_drop 4 autoFns).symm)
    (by t_kernel_rfl)

theorem link_check_ok :
    checkLinkList armLayout [] fullCert.chunks = true := by
  t_kernel_rfl

theorem ext1_len : ext1.length = 2 := rfl
theorem ext2_len : ext2.length = 4 := rfl
theorem fullCert_chunks : fullCert.numChunks = 5 := rfl
theorem fullCert_bound_pos : 0 < fullCert.bound "main_entry" := by decide

#assert_std3 fullCert
#assert_std3 link_check_ok

end LeanQbeTest.T.CertAutoExtArm64Test
