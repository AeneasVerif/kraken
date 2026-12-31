/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem

/-!
# Static PQC Certificates — ML-KEM Hybrid Switch Micro-Stubs Shard (24 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

theorem micro_stub_c0_cert : checkPqcCryptoImage micro_stub_c0 = true := by decide
theorem micro_stub_c1_cert : checkPqcCryptoImage micro_stub_c1 = true := by decide
theorem micro_stub_c2_cert : checkPqcCryptoImage micro_stub_c2 = true := by decide
theorem micro_stub_c3_cert : checkPqcCryptoImage micro_stub_c3 = true := by decide
theorem micro_stub_extdma_c0_cert : checkPqcCryptoImage micro_stub_extdma_c0 = true := by decide
theorem micro_stub_extdma_c1_cert : checkPqcCryptoImage micro_stub_extdma_c1 = true := by decide
theorem micro_stub_extdma_c2_cert : checkPqcCryptoImage micro_stub_extdma_c2 = true := by decide
theorem micro_stub_extdma_c3_cert : checkPqcCryptoImage micro_stub_extdma_c3 = true := by decide
theorem micro_stub_extdma_x31_c0_cert :
    checkPqcCryptoImage micro_stub_extdma_x31_c0 = true := by decide
theorem micro_stub_extdma_x31_c1_cert :
    checkPqcCryptoImage micro_stub_extdma_x31_c1 = true := by decide
theorem micro_stub_extdma_x31_c2_cert :
    checkPqcCryptoImage micro_stub_extdma_x31_c2 = true := by decide
theorem micro_stub_extdma_x31_c3_cert :
    checkPqcCryptoImage micro_stub_extdma_x31_c3 = true := by decide
theorem micro_stub_spmd_c0_cert : checkPqcCryptoImage micro_stub_spmd_c0 = true := by decide
theorem micro_stub_spmd_c1_cert : checkPqcCryptoImage micro_stub_spmd_c1 = true := by decide
theorem micro_stub_spmd_c2_cert : checkPqcCryptoImage micro_stub_spmd_c2 = true := by decide
theorem micro_stub_spmd_c3_cert : checkPqcCryptoImage micro_stub_spmd_c3 = true := by decide
theorem micro_stub_spmd_extdma_c0_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_c0 = true := by decide
theorem micro_stub_spmd_extdma_c1_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_c1 = true := by decide
theorem micro_stub_spmd_extdma_c2_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_c2 = true := by decide
theorem micro_stub_spmd_extdma_c3_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_c3 = true := by decide
theorem micro_stub_spmd_extdma_x31_c0_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_x31_c0 = true := by decide
theorem micro_stub_spmd_extdma_x31_c1_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_x31_c1 = true := by decide
theorem micro_stub_spmd_extdma_x31_c2_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_x31_c2 = true := by decide
theorem micro_stub_spmd_extdma_x31_c3_cert :
    checkPqcCryptoImage micro_stub_spmd_extdma_x31_c3 = true := by decide

theorem allMlKemHybridSwitchProtoImages_all_check :
    allMlKemHybridSwitchProtoImages.all checkPqcCryptoImage = true := by
  simp only [allMlKemHybridSwitchProtoImages, List.all_cons, List.all_nil, Bool.and_true,
    micro_stub_c0_cert, micro_stub_c1_cert, micro_stub_c2_cert, micro_stub_c3_cert,
    micro_stub_extdma_c0_cert, micro_stub_extdma_c1_cert, micro_stub_extdma_c2_cert,
    micro_stub_extdma_c3_cert, micro_stub_extdma_x31_c0_cert, micro_stub_extdma_x31_c1_cert,
    micro_stub_extdma_x31_c2_cert, micro_stub_extdma_x31_c3_cert, micro_stub_spmd_c0_cert,
    micro_stub_spmd_c1_cert, micro_stub_spmd_c2_cert, micro_stub_spmd_c3_cert,
    micro_stub_spmd_extdma_c0_cert, micro_stub_spmd_extdma_c1_cert,
    micro_stub_spmd_extdma_c2_cert, micro_stub_spmd_extdma_c3_cert,
    micro_stub_spmd_extdma_x31_c0_cert, micro_stub_spmd_extdma_x31_c1_cert,
    micro_stub_spmd_extdma_x31_c2_cert, micro_stub_spmd_extdma_x31_c3_cert]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
