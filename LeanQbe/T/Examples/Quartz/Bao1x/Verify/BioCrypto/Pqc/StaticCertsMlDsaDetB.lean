/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaDet

/-!
# Static PQC Certificates — ML-DSA 4-Bio Deterministic Shard B (31 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

def allMlDsaW74BioDetBImages : List BioCryptoImage := [
  w7_rm87_i32_c2, w7_rm87_i32_c3, w7_rm87_ovl_c0, w7_rm87_ovl_c1, w7_rm87_ovl_c2, w7_rm87_ovl_c3,
  w7_u44_sign_c0, w7_u44_sign_c1, w7_u44_sign_c2, w7_u44_sign_c3, w7_u65_sign_c0, w7_u65_sign_c1,
  w7_u65_sign_c2, w7_u65_sign_c3, w7_ver44_c0, w7_ver44_c1, w7_ver44_c2, w7_ver44_c3, w7_ver65_c0,
  w7_ver65_c1, w7_ver65_c2, w7_ver65_c3, w7_ver87_c0, w7_ver87_c1, w7_ver87_c2, w7_ver87_c3,
  w6_overlay_c0, w6_overlay_c1, w6_overlay_c2, w6_overlay_c3, w6_ovl_probe
]

theorem w7_rm87_i32_c2_cert : checkPqcCryptoImage w7_rm87_i32_c2 = true := by decide
theorem w7_rm87_i32_c3_cert : checkPqcCryptoImage w7_rm87_i32_c3 = true := by decide
theorem w7_rm87_ovl_c0_cert : checkPqcCryptoImage w7_rm87_ovl_c0 = true := by decide
theorem w7_rm87_ovl_c1_cert : checkPqcCryptoImage w7_rm87_ovl_c1 = true := by decide
theorem w7_rm87_ovl_c2_cert : checkPqcCryptoImage w7_rm87_ovl_c2 = true := by decide
theorem w7_rm87_ovl_c3_cert : checkPqcCryptoImage w7_rm87_ovl_c3 = true := by decide
theorem w7_u44_sign_c0_cert : checkPqcCryptoImage w7_u44_sign_c0 = true := by decide
theorem w7_u44_sign_c1_cert : checkPqcCryptoImage w7_u44_sign_c1 = true := by decide
theorem w7_u44_sign_c2_cert : checkPqcCryptoImage w7_u44_sign_c2 = true := by decide
theorem w7_u44_sign_c3_cert : checkPqcCryptoImage w7_u44_sign_c3 = true := by decide
theorem w7_u65_sign_c0_cert : checkPqcCryptoImage w7_u65_sign_c0 = true := by decide
theorem w7_u65_sign_c1_cert : checkPqcCryptoImage w7_u65_sign_c1 = true := by decide
theorem w7_u65_sign_c2_cert : checkPqcCryptoImage w7_u65_sign_c2 = true := by decide
theorem w7_u65_sign_c3_cert : checkPqcCryptoImage w7_u65_sign_c3 = true := by decide
theorem w7_ver44_c0_cert : checkPqcCryptoImage w7_ver44_c0 = true := by decide
theorem w7_ver44_c1_cert : checkPqcCryptoImage w7_ver44_c1 = true := by decide
theorem w7_ver44_c2_cert : checkPqcCryptoImage w7_ver44_c2 = true := by decide
theorem w7_ver44_c3_cert : checkPqcCryptoImage w7_ver44_c3 = true := by decide
theorem w7_ver65_c0_cert : checkPqcCryptoImage w7_ver65_c0 = true := by decide
theorem w7_ver65_c1_cert : checkPqcCryptoImage w7_ver65_c1 = true := by decide
theorem w7_ver65_c2_cert : checkPqcCryptoImage w7_ver65_c2 = true := by decide
theorem w7_ver65_c3_cert : checkPqcCryptoImage w7_ver65_c3 = true := by decide
theorem w7_ver87_c0_cert : checkPqcCryptoImage w7_ver87_c0 = true := by decide
theorem w7_ver87_c1_cert : checkPqcCryptoImage w7_ver87_c1 = true := by decide
theorem w7_ver87_c2_cert : checkPqcCryptoImage w7_ver87_c2 = true := by decide
theorem w7_ver87_c3_cert : checkPqcCryptoImage w7_ver87_c3 = true := by decide
theorem w6_overlay_c0_cert : checkPqcCryptoImage w6_overlay_c0 = true := by decide
theorem w6_overlay_c1_cert : checkPqcCryptoImage w6_overlay_c1 = true := by decide
theorem w6_overlay_c2_cert : checkPqcCryptoImage w6_overlay_c2 = true := by decide
theorem w6_overlay_c3_cert : checkPqcCryptoImage w6_overlay_c3 = true := by decide
theorem w6_ovl_probe_cert : checkPqcCryptoImage w6_ovl_probe = true := by decide

theorem w7_rm87_ovl_c0_blep001_free :
    checkBioHalfwords w7_rm87_ovl_c0.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm87_ovl_c0.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm87_ovl_c0.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm87_ovl_c0_cert

theorem w7_rm87_ovl_c1_blep001_free :
    checkBioHalfwords w7_rm87_ovl_c1.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm87_ovl_c1.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm87_ovl_c1.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm87_ovl_c1_cert

theorem w7_rm87_ovl_c2_blep001_free :
    checkBioHalfwords w7_rm87_ovl_c2.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm87_ovl_c2.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm87_ovl_c2.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm87_ovl_c2_cert

theorem w7_rm87_ovl_c3_blep001_free :
    checkBioHalfwords w7_rm87_ovl_c3.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_rm87_ovl_c3.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_rm87_ovl_c3.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_rm87_ovl_c3_cert

theorem w6_ovl_probe_blep001_free :
    checkBioHalfwords w6_ovl_probe.textHalfwords = true ∧
    checkBlep001RawHalfwords w6_ovl_probe.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w6_ovl_probe.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w6_ovl_probe_cert

theorem allMlDsaW74BioDetBImages_all_check :
    allMlDsaW74BioDetBImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaW74BioDetBImages, List.all_cons, List.all_nil, Bool.and_true,
    w7_rm87_i32_c2_cert, w7_rm87_i32_c3_cert, w7_rm87_ovl_c0_cert, w7_rm87_ovl_c1_cert,
    w7_rm87_ovl_c2_cert, w7_rm87_ovl_c3_cert, w7_u44_sign_c0_cert, w7_u44_sign_c1_cert,
    w7_u44_sign_c2_cert, w7_u44_sign_c3_cert, w7_u65_sign_c0_cert, w7_u65_sign_c1_cert,
    w7_u65_sign_c2_cert, w7_u65_sign_c3_cert, w7_ver44_c0_cert, w7_ver44_c1_cert,
    w7_ver44_c2_cert, w7_ver44_c3_cert, w7_ver65_c0_cert, w7_ver65_c1_cert, w7_ver65_c2_cert,
    w7_ver65_c3_cert, w7_ver87_c0_cert, w7_ver87_c1_cert, w7_ver87_c2_cert, w7_ver87_c3_cert,
    w6_overlay_c0_cert, w6_overlay_c1_cert, w6_overlay_c2_cert, w6_overlay_c3_cert,
    w6_ovl_probe_cert]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
