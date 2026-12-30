/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaOther

/-!
# Static PQC Certificates — ML-DSA 3-Bio Converged & 1-Bio Batch Shard (23 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem lane3_v5_c0_cert : checkPqcCryptoImage lane3_v5_c0 = true := by decide
theorem lane3_v5_c1_cert : checkPqcCryptoImage lane3_v5_c1 = true := by decide
theorem lane3_v5_c2_cert : checkPqcCryptoImage lane3_v5_c2 = true := by decide
theorem w5_dz3_4487_c0_cert : checkPqcCryptoImage w5_dz3_4487_c0 = true := by decide
theorem w5_dz3_4487_c1_cert : checkPqcCryptoImage w5_dz3_4487_c1 = true := by decide
theorem w5_dz3_4487_c2_cert : checkPqcCryptoImage w5_dz3_4487_c2 = true := by decide
theorem w5_dz3_65_c0_cert : checkPqcCryptoImage w5_dz3_65_c0 = true := by decide
theorem w5_dz3_65_c1_cert : checkPqcCryptoImage w5_dz3_65_c1 = true := by decide
theorem w5_dz3_65_c2_cert : checkPqcCryptoImage w5_dz3_65_c2 = true := by decide
theorem w5_fnt257_fused_cert : checkPqcCryptoImage w5_fnt257_fused = true := by decide
theorem w5_ntt769_fused_cert : checkPqcCryptoImage w5_ntt769_fused = true := by decide
theorem w5_ovl3_c0_cert : checkPqcCryptoImage w5_ovl3_c0 = true := by decide
theorem w5_ovl3_c1_cert : checkPqcCryptoImage w5_ovl3_c1 = true := by decide
theorem w5_ovl3_c2_cert : checkPqcCryptoImage w5_ovl3_c2 = true := by decide
theorem w5_ovl3_probe_cert : checkPqcCryptoImage w5_ovl3_probe = true := by decide

theorem w5_fnt257_fused_blep001_free :
    checkBioHalfwords w5_fnt257_fused.textHalfwords = true ∧
    checkBlep001RawHalfwords w5_fnt257_fused.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w5_fnt257_fused.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w5_fnt257_fused_cert

theorem w5_ntt769_fused_blep001_free :
    checkBioHalfwords w5_ntt769_fused.textHalfwords = true ∧
    checkBlep001RawHalfwords w5_ntt769_fused.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w5_ntt769_fused.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w5_ntt769_fused_cert

theorem allMlDsaW53BioConvergedImages_all_check :
    allMlDsaW53BioConvergedImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaW53BioConvergedImages, List.all_cons, List.all_nil, Bool.and_true,
    lane3_v5_c0_cert, lane3_v5_c1_cert, lane3_v5_c2_cert, w5_dz3_4487_c0_cert,
    w5_dz3_4487_c1_cert, w5_dz3_4487_c2_cert, w5_dz3_65_c0_cert, w5_dz3_65_c1_cert,
    w5_dz3_65_c2_cert, w5_fnt257_fused_cert, w5_ntt769_fused_cert, w5_ovl3_c0_cert,
    w5_ovl3_c1_cert, w5_ovl3_c2_cert, w5_ovl3_probe_cert]

theorem resident_1bio_v6_c0_cert : checkPqcCryptoImage resident_1bio_v6_c0 = true := by decide
theorem resident_1bio_v6_c1_cert : checkPqcCryptoImage resident_1bio_v6_c1 = true := by decide
theorem resident_1bio_v6_c2_cert : checkPqcCryptoImage resident_1bio_v6_c2 = true := by decide
theorem resident_1bio_v6_c3_cert : checkPqcCryptoImage resident_1bio_v6_c3 = true := by decide
theorem w6_dz_1bio_c0_cert : checkPqcCryptoImage w6_dz_1bio_c0 = true := by decide
theorem w6_dz_1bio_c1_cert : checkPqcCryptoImage w6_dz_1bio_c1 = true := by decide
theorem w6_dz_1bio_c2_cert : checkPqcCryptoImage w6_dz_1bio_c2 = true := by decide
theorem w6_dz_1bio_c3_cert : checkPqcCryptoImage w6_dz_1bio_c3 = true := by decide

theorem allMlDsaW6ShrinkBatch1BioImages_all_check :
    allMlDsaW6ShrinkBatch1BioImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaW6ShrinkBatch1BioImages, List.all_cons, List.all_nil, Bool.and_true,
    resident_1bio_v6_c0_cert, resident_1bio_v6_c1_cert, resident_1bio_v6_c2_cert,
    resident_1bio_v6_c3_cert, w6_dz_1bio_c0_cert, w6_dz_1bio_c1_cert, w6_dz_1bio_c2_cert,
    w6_dz_1bio_c3_cert]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
