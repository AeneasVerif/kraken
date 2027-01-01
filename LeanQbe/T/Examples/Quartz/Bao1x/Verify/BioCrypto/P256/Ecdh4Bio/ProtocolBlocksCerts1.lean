/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolBlocksCore

/-! # Parallel Kernel Certificates Shard (`Ecdh4Bio.ProtocolBlocksCerts1`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

@[expose] public section

theorem cert_stage12Z0 : checkMidBlock blkStage12Z0 0 initTok0 = true := by decide +kernel

theorem cert_sg1Bwd0 :
    checkMidBlock blkSafeGcd1Bwd0 1 initTok0 && checkStartsWaitA blkSafeGcd1Bwd0 2 = true := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
