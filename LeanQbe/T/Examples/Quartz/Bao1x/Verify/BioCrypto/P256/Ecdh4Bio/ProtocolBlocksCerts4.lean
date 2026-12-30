/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolBlocksCore

/-! # Parallel Kernel Certificates Shard (`Ecdh4Bio.ProtocolBlocksCerts4`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

@[expose] public section

theorem cert_madd12_0 :
    checkMidBlock (blkMadd12 0) 2 initTok0 && checkStartsWaitA (blkMadd12 0) 0 = true := by
  decide +kernel

theorem cert_madd12_1 :
    checkMidBlock (blkMadd12 1) 0 initTok0 && checkStartsWaitA (blkMadd12 1) 1 = true := by
  decide +kernel

theorem cert_madd12_2 :
    checkMidBlock (blkMadd12 2) 1 initTok0 && checkStartsWaitA (blkMadd12 2) 2 = true := by
  decide +kernel

theorem cert_s8EqDblPre :
    checkMidBlock blkStage8EqDblPre 2 initTokF1 && checkStartsWaitA blkStage8EqDblPre 0 = true := by
  decide +kernel

theorem cert_sg2Stage10 : checkFinalBlock blkSafeGcd2Stage10 = true := by decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
