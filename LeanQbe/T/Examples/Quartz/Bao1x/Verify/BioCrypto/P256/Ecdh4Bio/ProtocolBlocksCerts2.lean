/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolBlocksCore

/-! # Parallel Kernel Certificates Shard (`Ecdh4Bio.ProtocolBlocksCerts2`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

@[expose] public section

theorem cert_zaddu_0 :
    checkMidBlock (blkZaddu 0) 1 initTok0 && checkStartsWaitA (blkZaddu 0) 0 = true := by
  decide +kernel

theorem cert_zaddu_1 :
    checkMidBlock (blkZaddu 1) 2 initTok0 && checkStartsWaitA (blkZaddu 1) 1 = true := by
  decide +kernel

theorem cert_zaddu_2 :
    checkMidBlock (blkZaddu 2) 0 initTok0 && checkStartsWaitA (blkZaddu 2) 2 = true := by
  decide +kernel

theorem cert_bwdMid_0 :
    checkMidBlock (blkBwdMid 0) 1 initTok0 && checkStartsWaitA (blkBwdMid 0) 0 = true := by
  decide +kernel

theorem cert_bwdMid_1 :
    checkMidBlock (blkBwdMid 1) 2 initTok0 && checkStartsWaitA (blkBwdMid 1) 1 = true := by
  decide +kernel

theorem cert_bwdMid_2 :
    checkMidBlock (blkBwdMid 2) 0 initTok0 && checkStartsWaitA (blkBwdMid 2) 2 = true := by
  decide +kernel

theorem cert_bwdLast :
    checkMidBlock blkBwdLast 1 initTok0 && checkStartsWaitA blkBwdLast 0 = true := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
