/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaOther

/-!
# Static PQC Certificates — ML-DSA Online/Uncached & BIO-Only Shard (18 Unique Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem w7_fnt257_nttc_c0_cert : checkPqcCryptoImage w7_fnt257_nttc_c0 = true := by decide
theorem w7_fnt257_nttc_c1_cert : checkPqcCryptoImage w7_fnt257_nttc_c1 = true := by decide
theorem w7_fnt257_nttc_c2_cert : checkPqcCryptoImage w7_fnt257_nttc_c2 = true := by decide
theorem w7_fnt257_nttc_c3_cert : checkPqcCryptoImage w7_fnt257_nttc_c3 = true := by decide
theorem w7_ntt769_fused_cert : checkPqcCryptoImage w7_ntt769_fused = true := by decide
theorem w7_ntt769_nttc_c0_cert : checkPqcCryptoImage w7_ntt769_nttc_c0 = true := by decide
theorem w7_ntt769_nttc_c1_cert : checkPqcCryptoImage w7_ntt769_nttc_c1 = true := by decide
theorem w7_ntt769_nttc_c2_cert : checkPqcCryptoImage w7_ntt769_nttc_c2 = true := by decide
theorem w7_ntt769_nttc_c3_cert : checkPqcCryptoImage w7_ntt769_nttc_c3 = true := by decide
theorem w6_uncached4_c0_cert : checkPqcCryptoImage w6_uncached4_c0 = true := by decide
theorem w6_uncached4_c1_cert : checkPqcCryptoImage w6_uncached4_c1 = true := by decide
theorem w6_uncached4_c2_cert : checkPqcCryptoImage w6_uncached4_c2 = true := by decide
theorem w6_uncached4_c3_cert : checkPqcCryptoImage w6_uncached4_c3 = true := by decide
theorem w6_uncached_1bio_cert : checkPqcCryptoImage w6_uncached_1bio = true := by decide

theorem w7_fnt257_nttc_c0_blep001_free :
    checkBioHalfwords w7_fnt257_nttc_c0.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_fnt257_nttc_c0.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_fnt257_nttc_c0.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_fnt257_nttc_c0_cert

theorem w7_fnt257_nttc_c1_blep001_free :
    checkBioHalfwords w7_fnt257_nttc_c1.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_fnt257_nttc_c1.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_fnt257_nttc_c1.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_fnt257_nttc_c1_cert

theorem w7_fnt257_nttc_c2_blep001_free :
    checkBioHalfwords w7_fnt257_nttc_c2.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_fnt257_nttc_c2.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_fnt257_nttc_c2.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_fnt257_nttc_c2_cert

theorem w7_fnt257_nttc_c3_blep001_free :
    checkBioHalfwords w7_fnt257_nttc_c3.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_fnt257_nttc_c3.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_fnt257_nttc_c3.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_fnt257_nttc_c3_cert

theorem w7_ntt769_fused_blep001_free :
    checkBioHalfwords w7_ntt769_fused.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_ntt769_fused.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_ntt769_fused.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_ntt769_fused_cert

theorem w7_ntt769_nttc_c0_blep001_free :
    checkBioHalfwords w7_ntt769_nttc_c0.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_ntt769_nttc_c0.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_ntt769_nttc_c0.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_ntt769_nttc_c0_cert

theorem w7_ntt769_nttc_c1_blep001_free :
    checkBioHalfwords w7_ntt769_nttc_c1.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_ntt769_nttc_c1.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_ntt769_nttc_c1.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_ntt769_nttc_c1_cert

theorem w7_ntt769_nttc_c2_blep001_free :
    checkBioHalfwords w7_ntt769_nttc_c2.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_ntt769_nttc_c2.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_ntt769_nttc_c2.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_ntt769_nttc_c2_cert

theorem w7_ntt769_nttc_c3_blep001_free :
    checkBioHalfwords w7_ntt769_nttc_c3.textHalfwords = true ∧
    checkBlep001RawHalfwords w7_ntt769_nttc_c3.textHalfwords = true ∧
    checkNoDivRemRawHalfwords w7_ntt769_nttc_c3.textHalfwords = true :=
  checkPqc_textHalfwords_of_pureExec _ _ rfl w7_ntt769_nttc_c3_cert

theorem allMlDsaW7OnlineUniqueImages_all_check :
    allMlDsaW7OnlineUniqueImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaW7OnlineUniqueImages, List.all_cons, List.all_nil, Bool.and_true,
    w7_fnt257_nttc_c0_cert, w7_fnt257_nttc_c1_cert, w7_fnt257_nttc_c2_cert,
    w7_fnt257_nttc_c3_cert, w7_ntt769_fused_cert, w7_ntt769_nttc_c0_cert, w7_ntt769_nttc_c1_cert,
    w7_ntt769_nttc_c2_cert, w7_ntt769_nttc_c3_cert, w6_uncached4_c0_cert, w6_uncached4_c1_cert,
    w6_uncached4_c2_cert, w6_uncached4_c3_cert, w6_uncached_1bio_cert]

theorem w7_k0_cert : checkPqcCryptoImage w7_k0 = true := by decide
theorem w7_k1_cert : checkPqcCryptoImage w7_k1 = true := by decide
theorem w6_p0_cert : checkPqcCryptoImage w6_p0 = true := by decide
theorem w6_p1_cert : checkPqcCryptoImage w6_p1 = true := by decide

theorem allMlDsaW7BioOnlyImages_all_check :
    allMlDsaW7BioOnlyImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaW7BioOnlyImages, List.all_cons, List.all_nil, Bool.and_true, w7_k0_cert,
    w7_k1_cert, w6_p0_cert, w6_p1_cert]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
