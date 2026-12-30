/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem

/-!
# Static PQC Certificates — ML-KEM 4-Bio XP Shard (24 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

theorem k4_row4_1024_c0_cert : checkPqcCryptoImage k4_row4_1024_c0 = true := by decide
theorem k4_row4_1024_c1_cert : checkPqcCryptoImage k4_row4_1024_c1 = true := by decide
theorem k4_row4_1024_c2_cert : checkPqcCryptoImage k4_row4_1024_c2 = true := by decide
theorem k4_row4_1024_c3_cert : checkPqcCryptoImage k4_row4_1024_c3 = true := by decide
theorem k4_row4_512_c0_cert : checkPqcCryptoImage k4_row4_512_c0 = true := by decide
theorem k4_row4_512_c1_cert : checkPqcCryptoImage k4_row4_512_c1 = true := by decide
theorem k4_row4_512_c2_cert : checkPqcCryptoImage k4_row4_512_c2 = true := by decide
theorem k4_row4_512_c3_cert : checkPqcCryptoImage k4_row4_512_c3 = true := by decide
theorem k4_row4_768_c0_cert : checkPqcCryptoImage k4_row4_768_c0 = true := by decide
theorem k4_row4_768_c1_cert : checkPqcCryptoImage k4_row4_768_c1 = true := by decide
theorem k4_row4_768_c2_cert : checkPqcCryptoImage k4_row4_768_c2 = true := by decide
theorem k4_row4_768_c3_cert : checkPqcCryptoImage k4_row4_768_c3 = true := by decide
theorem k4_split4_1024_c0_cert : checkPqcCryptoImage k4_split4_1024_c0 = true := by decide
theorem k4_split4_1024_c1_cert : checkPqcCryptoImage k4_split4_1024_c1 = true := by decide
theorem k4_split4_1024_c2_cert : checkPqcCryptoImage k4_split4_1024_c2 = true := by decide
theorem k4_split4_1024_c3_cert : checkPqcCryptoImage k4_split4_1024_c3 = true := by decide
theorem k4_split4_512_c0_cert : checkPqcCryptoImage k4_split4_512_c0 = true := by decide
theorem k4_split4_512_c1_cert : checkPqcCryptoImage k4_split4_512_c1 = true := by decide
theorem k4_split4_512_c2_cert : checkPqcCryptoImage k4_split4_512_c2 = true := by decide
theorem k4_split4_512_c3_cert : checkPqcCryptoImage k4_split4_512_c3 = true := by decide
theorem k4_split4_768_c0_cert : checkPqcCryptoImage k4_split4_768_c0 = true := by decide
theorem k4_split4_768_c1_cert : checkPqcCryptoImage k4_split4_768_c1 = true := by decide
theorem k4_split4_768_c2_cert : checkPqcCryptoImage k4_split4_768_c2 = true := by decide
theorem k4_split4_768_c3_cert : checkPqcCryptoImage k4_split4_768_c3 = true := by decide

theorem allMlKemK44BioXpImages_all_check :
    allMlKemK44BioXpImages.all checkPqcCryptoImage = true := by
  simp only [allMlKemK44BioXpImages, List.all_cons, List.all_nil, Bool.and_true,
    k4_row4_1024_c0_cert, k4_row4_1024_c1_cert, k4_row4_1024_c2_cert, k4_row4_1024_c3_cert,
    k4_row4_512_c0_cert, k4_row4_512_c1_cert, k4_row4_512_c2_cert, k4_row4_512_c3_cert,
    k4_row4_768_c0_cert, k4_row4_768_c1_cert, k4_row4_768_c2_cert, k4_row4_768_c3_cert,
    k4_split4_1024_c0_cert, k4_split4_1024_c1_cert, k4_split4_1024_c2_cert,
    k4_split4_1024_c3_cert, k4_split4_512_c0_cert, k4_split4_512_c1_cert, k4_split4_512_c2_cert,
    k4_split4_512_c3_cert, k4_split4_768_c0_cert, k4_split4_768_c1_cert, k4_split4_768_c2_cert,
    k4_split4_768_c3_cert]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
