/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolBlocksCore

/-! # Parallel Kernel Certificates Shard (`Ecdh4Bio.ProtocolBlocksCerts3`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

@[expose] public section

theorem cert_win64DblPre :
    checkMidBlock blkWin64DblPre 0 initTokF1 && checkStartsWaitA blkWin64DblPre 1 = true := by
  decide +kernel

theorem cert_dblPre_0 :
    checkMidBlock (blkDblPreScan 0) 1 initTokF1 && checkStartsWaitA (blkDblPreScan 0) 0 = true := by
  decide +kernel

theorem cert_dblPre_1 :
    checkMidBlock (blkDblPreScan 1) 2 initTokF1 && checkStartsWaitA (blkDblPreScan 1) 1 = true := by
  decide +kernel

theorem cert_dblPre_2 :
    checkMidBlock (blkDblPreScan 2) 0 initTokF1 && checkStartsWaitA (blkDblPreScan 2) 2 = true := by
  decide +kernel

theorem cert_dblMid_0 :
    checkMidBlock (blkDblIterMid 0) 1 initTokF1 && checkStartsWaitA (blkDblIterMid 0) 0 = true := by
  decide +kernel

theorem cert_dblMid_1 :
    checkMidBlock (blkDblIterMid 1) 2 initTokF1 && checkStartsWaitA (blkDblIterMid 1) 1 = true := by
  decide +kernel

theorem cert_dblMid_2 :
    checkMidBlock (blkDblIterMid 2) 0 initTokF1 && checkStartsWaitA (blkDblIterMid 2) 2 = true := by
  decide +kernel

theorem cert_dblLast_0 :
    checkMidBlock (blkDblIterLast 0) 1 initTok0 &&
      checkStartsWaitA (blkDblIterLast 0) 0 = true := by
  decide +kernel

theorem cert_dblLast_1 :
    checkMidBlock (blkDblIterLast 1) 2 initTok0 &&
      checkStartsWaitA (blkDblIterLast 1) 1 = true := by
  decide +kernel

theorem cert_dblLast_2 :
    checkMidBlock (blkDblIterLast 2) 0 initTok0 &&
      checkStartsWaitA (blkDblIterLast 2) 2 = true := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
