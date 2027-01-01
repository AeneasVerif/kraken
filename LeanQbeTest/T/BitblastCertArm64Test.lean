/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.Flat
import LeanQbeTest.T.BitblastCertCommon
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Proofs.Full
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbeTest.T.BitblastCertCommon
meta import LeanQbeTest.T.BitblastCertArm64
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Bitblast AAPCS64 Arm64 Certificate Audit & Sanity (`BitblastCertArm64Test`)

Kept separate from `BitblastCertX64Test.lean` so `Kraken.X64.Syntax` and
`Kraken.AArch64.Syntax` remain strictly isolated in separate Lean modules.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BitblastCertArm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.BitblastCertCommon
open LeanQbeTest.T.BitblastCertArm64

#guard checkBitblastLinkedInvariants
#guard checkBitblastEmitAsm armIsa armLegalTarget toAsm

theorem audit_bounds_len : bitblastArm64Cert.bounds.length = 65 :=
  bitblastCert_bounds_len bitblastArm64Cert
theorem audit_maxBound_le : bitblastArm64Cert.bound "bv_solve_bytes" ≤ 2048 :=
  bitblastCert_maxBound_le bitblastArm64Cert

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbeTest.T.BitblastCertArm64.bitblastArm64Cert,
  ``LeanQbeTest.T.BitblastCertArm64.bitblastArm64_legalSigAll,
  ``LeanQbeTest.T.BitblastCertArm64.bitblastArm64_bv_solve_bytes_fnSpec,
  ``LeanQbeTest.T.BitblastCertArm64.bitblastArm64_host_bv_solve_bytes_fnSpec,
  ``LeanQbeTest.T.BitblastCertArm64.bitblastArm64_bv_solve_bytes_unsat_sound,
  ``LeanQbeTest.T.BitblastCertArm64.bitblastArm64_host_bv_solve_bytes_unsat_sound,
  ``LeanQbeTest.T.BitblastCertArm64.bitblastArm64_nv_unsat_run]
end LeanQbeTest.T.BitblastCertArm64Test
