/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem

/-!
# Static PQC Certificates — ML-KEM 3/1-Bio, BIO-Only Turbo & BaoWeb Prod Shard (33 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

theorem k4_1bio_1024_c0_cert : checkPqcCryptoImage k4_1bio_1024_c0 = true := by decide
theorem k4_1bio_1024_c1_cert : checkPqcCryptoImage k4_1bio_1024_c1 = true := by decide
theorem k4_1bio_1024_c2_cert : checkPqcCryptoImage k4_1bio_1024_c2 = true := by decide
theorem k4_1bio_1024_c3_cert : checkPqcCryptoImage k4_1bio_1024_c3 = true := by decide
theorem k4_1bio_512_c0_cert : checkPqcCryptoImage k4_1bio_512_c0 = true := by decide
theorem k4_1bio_512_c1_cert : checkPqcCryptoImage k4_1bio_512_c1 = true := by decide
theorem k4_1bio_512_c2_cert : checkPqcCryptoImage k4_1bio_512_c2 = true := by decide
theorem k4_1bio_512_c3_cert : checkPqcCryptoImage k4_1bio_512_c3 = true := by decide
theorem k4_1bio_768_c0_cert : checkPqcCryptoImage k4_1bio_768_c0 = true := by decide
theorem k4_1bio_768_c1_cert : checkPqcCryptoImage k4_1bio_768_c1 = true := by decide
theorem k4_1bio_768_c2_cert : checkPqcCryptoImage k4_1bio_768_c2 = true := by decide
theorem k4_1bio_768_c3_cert : checkPqcCryptoImage k4_1bio_768_c3 = true := by decide
theorem k4_mlkem3_1024_c0_cert : checkPqcCryptoImage k4_mlkem3_1024_c0 = true := by decide
theorem k4_mlkem3_1024_c1_cert : checkPqcCryptoImage k4_mlkem3_1024_c1 = true := by decide
theorem k4_mlkem3_1024_c2_cert : checkPqcCryptoImage k4_mlkem3_1024_c2 = true := by decide
theorem k4_mlkem3_512_c0_cert : checkPqcCryptoImage k4_mlkem3_512_c0 = true := by decide
theorem k4_mlkem3_512_c1_cert : checkPqcCryptoImage k4_mlkem3_512_c1 = true := by decide
theorem k4_mlkem3_512_c2_cert : checkPqcCryptoImage k4_mlkem3_512_c2 = true := by decide
theorem k4_mlkem3_768_c0_cert : checkPqcCryptoImage k4_mlkem3_768_c0 = true := by decide
theorem k4_mlkem3_768_c1_cert : checkPqcCryptoImage k4_mlkem3_768_c1 = true := by decide
theorem k4_mlkem3_768_c2_cert : checkPqcCryptoImage k4_mlkem3_768_c2 = true := by decide

theorem allMlKemK43Bio1BioXpImages_all_check :
    allMlKemK43Bio1BioXpImages.all checkPqcCryptoImage = true := by
  simp only [allMlKemK43Bio1BioXpImages, List.all_cons, List.all_nil, Bool.and_true,
    k4_1bio_1024_c0_cert, k4_1bio_1024_c1_cert, k4_1bio_1024_c2_cert, k4_1bio_1024_c3_cert,
    k4_1bio_512_c0_cert, k4_1bio_512_c1_cert, k4_1bio_512_c2_cert, k4_1bio_512_c3_cert,
    k4_1bio_768_c0_cert, k4_1bio_768_c1_cert, k4_1bio_768_c2_cert, k4_1bio_768_c3_cert,
    k4_mlkem3_1024_c0_cert, k4_mlkem3_1024_c1_cert, k4_mlkem3_1024_c2_cert, k4_mlkem3_512_c0_cert,
    k4_mlkem3_512_c1_cert, k4_mlkem3_512_c2_cert, k4_mlkem3_768_c0_cert, k4_mlkem3_768_c1_cert,
    k4_mlkem3_768_c2_cert]

theorem mlkem_k0_cert : checkPqcCryptoImage mlkem_k0 = true := by decide
theorem mlkem_k1_cert : checkPqcCryptoImage mlkem_k1 = true := by decide
theorem mlkem_k2_cert : checkPqcCryptoImage mlkem_k2 = true := by decide
theorem mlkem_p1024_2_cert : checkPqcCryptoImage mlkem_p1024_2 = true := by decide
theorem mlkem_p1024_3_cert : checkPqcCryptoImage mlkem_p1024_3 = true := by decide
theorem mlkem_p512_2_cert : checkPqcCryptoImage mlkem_p512_2 = true := by decide
theorem mlkem_p512_3_cert : checkPqcCryptoImage mlkem_p512_3 = true := by decide
theorem mlkem_p768_2_cert : checkPqcCryptoImage mlkem_p768_2 = true := by decide
theorem mlkem_p768_3_cert : checkPqcCryptoImage mlkem_p768_3 = true := by decide

theorem allMlKemK3BioOnlyTurboImages_all_check :
    allMlKemK3BioOnlyTurboImages.all checkPqcCryptoImage = true := by
  simp only [allMlKemK3BioOnlyTurboImages, List.all_cons, List.all_nil, Bool.and_true,
    mlkem_k0_cert, mlkem_k1_cert, mlkem_k2_cert, mlkem_p1024_2_cert, mlkem_p1024_3_cert,
    mlkem_p512_2_cert, mlkem_p512_3_cert, mlkem_p768_2_cert, mlkem_p768_3_cert]

theorem k4_mlkem3_768_prod_c0_cert : checkPqcCryptoImage k4_mlkem3_768_prod_c0 = true := by decide
theorem k4_mlkem3_768_prod_c1_cert : checkPqcCryptoImage k4_mlkem3_768_prod_c1 = true := by decide
theorem k4_mlkem3_768_prod_c2_cert : checkPqcCryptoImage k4_mlkem3_768_prod_c2 = true := by decide

theorem k4_mlkem3_768_prod_c0_no_x19_cert :
    checkPqcNoX19Image k4_mlkem3_768_prod_c0 = true := by decide
theorem k4_mlkem3_768_prod_c1_no_x19_cert :
    checkPqcNoX19Image k4_mlkem3_768_prod_c1 = true := by decide
theorem k4_mlkem3_768_prod_c2_no_x19_cert :
    checkPqcNoX19Image k4_mlkem3_768_prod_c2 = true := by decide

theorem allMlKemBaoWebProd768Images_all_check :
    allMlKemBaoWebProd768Images.all checkPqcCryptoImage = true := by
  simp only [allMlKemBaoWebProd768Images, List.all_cons, List.all_nil, Bool.and_true,
    k4_mlkem3_768_prod_c0_cert, k4_mlkem3_768_prod_c1_cert, k4_mlkem3_768_prod_c2_cert]

theorem allMlKemBaoWebProd768Images_all_no_x19 :
    allMlKemBaoWebProd768Images.all checkPqcNoX19Image = true := by
  simp only [allMlKemBaoWebProd768Images, List.all_cons, List.all_nil, Bool.and_true,
    k4_mlkem3_768_prod_c0_no_x19_cert, k4_mlkem3_768_prod_c1_no_x19_cert,
    k4_mlkem3_768_prod_c2_no_x19_cert]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
