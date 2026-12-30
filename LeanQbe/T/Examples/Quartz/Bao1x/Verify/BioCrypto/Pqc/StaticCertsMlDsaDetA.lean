/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaDet

/-!
# Static PQC Certificates — ML-DSA 4-Bio Deterministic Shard A (31 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

def allMlDsaW74BioDetAImages : List BioCryptoImage := [
  w7_check3_c0, w7_check3_c1, w7_check3_c2, w7_check3_c3, w7_dz_4487_c0, w7_dz_4487_c1,
  w7_dz_4487_c2, w7_dz_4487_c3, w7_dz_65_c0, w7_dz_65_c1, w7_dz_65_c2, w7_dz_65_c3,
  w7_fnt257_fused, w7_rm44_i32_c0, w7_rm44_i32_c1, w7_rm44_i32_c2, w7_rm44_i32_c3, w7_rm44_ovl_c0,
  w7_rm44_ovl_c1, w7_rm44_ovl_c2, w7_rm44_ovl_c3, w7_rm65_i32_c0, w7_rm65_i32_c1, w7_rm65_i32_c2,
  w7_rm65_i32_c3, w7_rm65_ovl_c0, w7_rm65_ovl_c1, w7_rm65_ovl_c2, w7_rm65_ovl_c3, w7_rm87_i32_c0,
  w7_rm87_i32_c1
]

theorem w7_check3_c0_cert : checkPqcCryptoImage w7_check3_c0 = true := by decide
theorem w7_check3_c1_cert : checkPqcCryptoImage w7_check3_c1 = true := by decide
theorem w7_check3_c2_cert : checkPqcCryptoImage w7_check3_c2 = true := by decide
theorem w7_check3_c3_cert : checkPqcCryptoImage w7_check3_c3 = true := by decide
theorem w7_dz_4487_c0_cert : checkPqcCryptoImage w7_dz_4487_c0 = true := by decide
theorem w7_dz_4487_c1_cert : checkPqcCryptoImage w7_dz_4487_c1 = true := by decide
theorem w7_dz_4487_c2_cert : checkPqcCryptoImage w7_dz_4487_c2 = true := by decide
theorem w7_dz_4487_c3_cert : checkPqcCryptoImage w7_dz_4487_c3 = true := by decide
theorem w7_dz_65_c0_cert : checkPqcCryptoImage w7_dz_65_c0 = true := by decide
theorem w7_dz_65_c1_cert : checkPqcCryptoImage w7_dz_65_c1 = true := by decide
theorem w7_dz_65_c2_cert : checkPqcCryptoImage w7_dz_65_c2 = true := by decide
theorem w7_dz_65_c3_cert : checkPqcCryptoImage w7_dz_65_c3 = true := by decide
theorem w7_fnt257_fused_cert : checkPqcCryptoImage w7_fnt257_fused = true := by decide
theorem w7_rm44_i32_c0_cert : checkPqcCryptoImage w7_rm44_i32_c0 = true := by decide
theorem w7_rm44_i32_c1_cert : checkPqcCryptoImage w7_rm44_i32_c1 = true := by decide
theorem w7_rm44_i32_c2_cert : checkPqcCryptoImage w7_rm44_i32_c2 = true := by decide
theorem w7_rm44_i32_c3_cert : checkPqcCryptoImage w7_rm44_i32_c3 = true := by decide
theorem w7_rm44_ovl_c0_cert : checkPqcCryptoImage w7_rm44_ovl_c0 = true := by decide
theorem w7_rm44_ovl_c1_cert : checkPqcCryptoImage w7_rm44_ovl_c1 = true := by decide
theorem w7_rm44_ovl_c2_cert : checkPqcCryptoImage w7_rm44_ovl_c2 = true := by decide
theorem w7_rm44_ovl_c3_cert : checkPqcCryptoImage w7_rm44_ovl_c3 = true := by decide
theorem w7_rm65_i32_c0_cert : checkPqcCryptoImage w7_rm65_i32_c0 = true := by decide
theorem w7_rm65_i32_c1_cert : checkPqcCryptoImage w7_rm65_i32_c1 = true := by decide
theorem w7_rm65_i32_c2_cert : checkPqcCryptoImage w7_rm65_i32_c2 = true := by decide
theorem w7_rm65_i32_c3_cert : checkPqcCryptoImage w7_rm65_i32_c3 = true := by decide
theorem w7_rm65_ovl_c0_cert : checkPqcCryptoImage w7_rm65_ovl_c0 = true := by decide
theorem w7_rm65_ovl_c1_cert : checkPqcCryptoImage w7_rm65_ovl_c1 = true := by decide
theorem w7_rm65_ovl_c2_cert : checkPqcCryptoImage w7_rm65_ovl_c2 = true := by decide
theorem w7_rm65_ovl_c3_cert : checkPqcCryptoImage w7_rm65_ovl_c3 = true := by decide
theorem w7_rm87_i32_c0_cert : checkPqcCryptoImage w7_rm87_i32_c0 = true := by decide
theorem w7_rm87_i32_c1_cert : checkPqcCryptoImage w7_rm87_i32_c1 = true := by decide

theorem w7_fnt257_fused_blep001_free :
    checkBioHalfwords w7_fnt257_fused.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_fnt257_fused.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_fnt257_fused.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_fnt257_fused_cert

theorem w7_rm44_ovl_c0_blep001_free :
    checkBioHalfwords w7_rm44_ovl_c0.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm44_ovl_c0.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm44_ovl_c0.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm44_ovl_c0_cert

theorem w7_rm44_ovl_c1_blep001_free :
    checkBioHalfwords w7_rm44_ovl_c1.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm44_ovl_c1.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm44_ovl_c1.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm44_ovl_c1_cert

theorem w7_rm44_ovl_c2_blep001_free :
    checkBioHalfwords w7_rm44_ovl_c2.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm44_ovl_c2.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm44_ovl_c2.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm44_ovl_c2_cert

theorem w7_rm44_ovl_c3_blep001_free :
    checkBioHalfwords w7_rm44_ovl_c3.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm44_ovl_c3.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm44_ovl_c3.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm44_ovl_c3_cert

theorem w7_rm65_ovl_c0_blep001_free :
    checkBioHalfwords w7_rm65_ovl_c0.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm65_ovl_c0.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm65_ovl_c0.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm65_ovl_c0_cert

theorem w7_rm65_ovl_c1_blep001_free :
    checkBioHalfwords w7_rm65_ovl_c1.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm65_ovl_c1.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm65_ovl_c1.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm65_ovl_c1_cert

theorem w7_rm65_ovl_c2_blep001_free :
    checkBioHalfwords w7_rm65_ovl_c2.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm65_ovl_c2.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm65_ovl_c2.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm65_ovl_c2_cert

theorem w7_rm65_ovl_c3_blep001_free :
    checkBioHalfwords w7_rm65_ovl_c3.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm65_ovl_c3.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm65_ovl_c3.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm65_ovl_c3_cert

theorem allMlDsaW74BioDetAImages_all_check :
    allMlDsaW74BioDetAImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaW74BioDetAImages, List.all_cons, List.all_nil, Bool.and_true,
    w7_check3_c0_cert, w7_check3_c1_cert, w7_check3_c2_cert, w7_check3_c3_cert,
    w7_dz_4487_c0_cert, w7_dz_4487_c1_cert, w7_dz_4487_c2_cert, w7_dz_4487_c3_cert,
    w7_dz_65_c0_cert, w7_dz_65_c1_cert, w7_dz_65_c2_cert, w7_dz_65_c3_cert, w7_fnt257_fused_cert,
    w7_rm44_i32_c0_cert, w7_rm44_i32_c1_cert, w7_rm44_i32_c2_cert, w7_rm44_i32_c3_cert,
    w7_rm44_ovl_c0_cert, w7_rm44_ovl_c1_cert, w7_rm44_ovl_c2_cert, w7_rm44_ovl_c3_cert,
    w7_rm65_i32_c0_cert, w7_rm65_i32_c1_cert, w7_rm65_i32_c2_cert, w7_rm65_i32_c3_cert,
    w7_rm65_ovl_c0_cert, w7_rm65_ovl_c1_cert, w7_rm65_ovl_c2_cert, w7_rm65_ovl_c3_cert,
    w7_rm87_i32_c0_cert, w7_rm87_i32_c1_cert]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
